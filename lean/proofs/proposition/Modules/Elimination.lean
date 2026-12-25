import FiniteSearch
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace FlatSign
open Polynomial Finset
abbrev Bi := Polynomial (Polynomial ℤ)

inductive Size : Bi → ℕ → Prop
| zero : Size 0 0
| unit (a b : ℕ) : Size (C ((Polynomial.X : Polynomial ℤ)^b) * Polynomial.X^a) 1
| neg {p n} : Size p n → Size (-p) n
| add {p q m n} : Size p m → Size q n → Size (p+q) (m+n)
| mono {p m n} : Size p m → m ≤ n → Size p n

namespace Size
variable {p q : Bi} {m n : ℕ}

lemma shift (h : Size p m) (a b : ℕ) :
    Size (p * (C ((Polynomial.X : Polynomial ℤ)^b) * Polynomial.X^a)) m := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | unit i j =>
    rw [mul_mul_mul_comm,← map_mul,← pow_add,← pow_add]
    exact .unit _ _
  | neg _ ih => convert ih.neg using 1; ring
  | add _ _ ih ig => rw [add_mul]; exact .add ih ig
  | mono _ h ih => exact .mono ih h

lemma mul (hp : Size p m) (hq : Size q n) : Size (p*q) (m*n) := by
  induction hq with
  | zero => rw [mul_zero,mul_zero]; exact .zero
  | unit a b => rw [mul_one]; exact hp.shift a b
  | neg _ ih => convert ih.neg using 1; ring
  | add _ _ ih ig => rw [mul_add,mul_add]; exact .add ih ig
  | mono _ h ih => exact .mono ih (Nat.mul_le_mul_left _ h)

lemma coeff_bound (h : Size p m) (a b : ℕ) :
    |(p.coeff a).coeff b| ≤ (m:ℤ) := by
  induction h with
  | zero => simp
  | unit i j =>
    simp only [coeff_C_mul,coeff_X_pow]
    split <;> simp [coeff_X_pow]; split <;> simp
  | neg _ ih => simpa using ih
  | add _ _ ih ig =>
    rw [coeff_add,coeff_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ih ig)
  | mono _ h ih => exact ih.trans (by exact_mod_cast h)

lemma one : Size 1 1 := by simpa using unit 0 0
lemma eps : Size Polynomial.X 1 := by simpa using unit 1 0
lemma z : Size (C Polynomial.X) 1 := by simpa using unit 0 1
lemma const (d : ℤ) : Size (C (C d)) d.natAbs := by
  have a (n : ℕ) : Size (C (C (n:ℤ))) n := by
    induction n with
    | zero => simpa using Size.zero
    | succ n ih => simpa using ih.add one
  cases d with
  | ofNat n => exact a n
  | negSucc n => simpa using (a (n+1)).neg
end Size
end FlatSign

namespace FlatSign.Size
open Finset Matrix
variable {ι : Type} {m : ℕ}
lemma total (s : Finset ι) (p : ι → Bi) (h : ∀ i, Size (p i) m) :
    Size (∑ i ∈ s, p i) (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Size.zero
  | @insert i s hs ih =>
    rw [sum_insert hs,card_insert_of_notMem hs,add_mul,one_mul,add_comm (s.card*m)]
    exact (h i).add ih
lemma product (s : Finset ι) (p : ι → Bi) (h : ∀ i, Size (p i) m) :
    Size (∏ i ∈ s, p i) (m^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Size.one
  | @insert i s hs ih =>
    rw [prod_insert hs,card_insert_of_notMem hs,pow_succ']
    exact (h i).mul ih

theorem det [Fintype ι] [DecidableEq ι] (A : Matrix ι ι Bi)
    (h : ∀ i j, Size (A i j) m) {N : ℕ} (b : Fintype.card ι ≤ N)
    (hn : 0 < N) (hm : 0 < m) : Size A.det ((N*m)^N) := by
  rw [Matrix.det_apply]
  have entry (σ : Equiv.Perm ι) :
      Size (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (m^Fintype.card ι) := by
    have p := product univ (fun i => A (σ i) i) (fun i => h _ _)
    rw [card_univ] at p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with l|l
    · simpa [l] using p
    · simpa [l,Units.smul_def] using p.neg
  refine (total univ _ entry).mono ?_
  rw [card_univ,Fintype.card_perm]
  calc
    _ ≤ N^Fintype.card ι * m^Fintype.card ι :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left b _))
    _ = (N*m)^Fintype.card ι := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) b
end FlatSign.Size

namespace FlatSign
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def pencil (A : Matrix ι ι ℤ) (t : ι → Bool) : Matrix ι ι Bi :=
  diagonal (fun i => if t i then Polynomial.X else C Polynomial.X) -
    A.map (fun x => C (C x))

noncomputable def mergeVars : Bi →+* Polynomial ℤ :=
  eval₂RingHom (RingHom.id _) Polynomial.X

lemma pencil_nonzero (A : Matrix ι ι ℤ) (t : ι → Bool) :
    (pencil A t).det ≠ 0 := by
  have h : mergeVars.mapMatrix (pencil A t) = charmatrix A := by
    have a : mergeVars Polynomial.X = Polynomial.X := eval₂_X _ _
    have b (p : Polynomial ℤ) : mergeVars (C p) = p := eval₂_C _ _
    apply Matrix.ext
    intro i j
    change mergeVars (pencil A t i j) = _
    rw [pencil,Matrix.sub_apply,Matrix.map_apply,map_sub,b]
    by_cases l : i = j
    · subst j
      rw [charmatrix_apply_eq,diagonal_apply_eq]
      split <;> simp [a,b]
    · rw [charmatrix_apply_ne _ _ _ l,diagonal_apply_ne _ l,map_zero,zero_sub]
  intro e
  apply A.charpoly_monic.ne_zero
  change (charmatrix A).det = 0
  rw [← h,← RingHom.map_det,e,map_zero]

omit [Fintype ι] in
lemma pencil_size (A : Matrix ι ι ℤ) (t : ι → Bool) {m : ℕ}
    (h : ∀ i j, (A i j).natAbs ≤ m) (i j : ι) :
    Size (pencil A t i j) (1+m) := by
  rw [pencil,Matrix.sub_apply,sub_eq_add_neg,Matrix.map_apply]
  refine Size.add ?_ (Size.neg ((Size.const _).mono (h i j)))
  by_cases l : i = j
  · subst j
    rw [diagonal_apply_eq]
    split
    · exact Size.eps
    · exact Size.z
  · rw [diagonal_apply_ne _ l]
    exact Size.zero.mono (by decide)
end FlatSign

namespace FlatSign
open Polynomial IsFractionRing
lemma den_bound {p : Polynomial ℤ} (nz : p ≠ 0) (q : ℚ) (h : aeval (q:ℝ) p = 0) :
    (q.den:ℤ) ≤ |p.leadingCoeff| := by
  have hq : aeval q p = 0 := by
    apply (Rat.cast_injective (α:=ℝ))
    rw [Rat.cast_zero]
    change algebraMap ℚ ℝ (aeval q p) = 0
    rw [← aeval_algebraMap_apply]
    exact h
  have dvd : (q.den:ℤ) ∣ (den ℤ q:ℤ) := by
    have eq : Rat.divInt (num ℤ q) (den ℤ q : ℤ) = q := by
      rw [Rat.divInt_eq_div]
      simpa using mk'_num_den' ℤ q
    simpa only [eq] using Rat.den_dvd (num ℤ q) (den ℤ q : ℤ)
  have g := dvd.trans (den_dvd_of_is_root hq)
  exact Int.le_of_dvd (abs_pos.mpr (leadingCoeff_ne_zero.mpr nz)) (by
    rcases le_total 0 p.leadingCoeff with l|l
    · rwa [abs_of_nonneg l]
    · rwa [abs_of_nonpos l,dvd_neg])
end FlatSign

namespace FlatSign
open Filter Topology Polynomial
noncomputable def ev (e z : ℝ) : Bi →+* ℝ :=
  eval₂RingHom (aeval z).toRingHom e

@[simp] lemma evX (e z : ℝ) : ev e z Polynomial.X = e := eval₂_X _ _
@[simp] lemma evC (e z : ℝ) (p : Polynomial ℤ) : ev e z (C p) = aeval z p := eval₂_C _ _

lemma ev_lim (p : Bi) {z : ℝ → ℝ} {q : ℝ} (h : Tendsto z (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun e => ev e (z e) p) (𝓝[>] 0) (𝓝 (ev 0 q p)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,evC,evX]
    have u : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (a.continuousAt_aeval.tendsto.comp h).mul (u.pow n)

lemma extract {p : Bi} (nz : p ≠ 0) {z : ℝ → ℝ} {q : ℝ}
    (h : Tendsto z (𝓝[>] 0) (𝓝 q))
    (roots : ∀ᶠ e in 𝓝[>] (0:ℝ), ev e (z e) p = 0) :
    ∃ d, p.coeff d ≠ 0 ∧ aeval q (p.coeff d) = 0 := by
  let d := p.natTrailingDegree
  refine ⟨d,trailingCoeff_nonzero_iff_nonzero.mpr nz,?_⟩
  obtain ⟨f,eq⟩ := X_pow_dvd_iff.mpr (show ∀ i < d, p.coeff i = 0 from
    fun i hi => by_contra fun ne => (not_le.mpr hi) (natTrailingDegree_le_of_ne_zero ne))
  have a : p.coeff d = f.coeff 0 := by
    rw [eq, mul_comm]
    simpa using coeff_mul_X_pow f d 0
  have b : ∀ᶠ e in 𝓝[>] (0:ℝ), ev e (z e) f = 0 := by
    filter_upwards [roots,self_mem_nhdsWithin] with e he hp
    rw [eq,map_mul,map_pow,evX] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (ne_of_gt hp))
  have c := tendsto_nhds_unique (ev_lim f h) ((tendsto_const_nhds (x:=(0:ℝ))).congr' (b.mono fun _ h => h.symm))
  rw [a]
  have u := congrArg (ev 0 q) (divX_mul_X_add f)
  simpa only [map_add,map_mul,evX,evC,mul_zero,zero_add,c] using u
end FlatSign

namespace FlatSign
open Matrix Polynomial Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eliminate (A : Matrix ι ι ℤ) (t : ι → Bool) {m N : ℕ}
    (h : ∀ i j, (A i j).natAbs ≤ m) (b : Fintype.card ι ≤ N)
    (hn : 0 < N) {q : ℚ} {z : ℝ → ℝ} (l : Tendsto z (𝓝[>] 0) (𝓝 (q:ℝ)))
    (roots : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ v : ι → ℝ, v ≠ 0 ∧
      ∀ i, (if t i then e else z e) * v i = ∑ j, (A i j:ℝ) * v j) :
    q.den ≤ (N*(1+m))^N := by
  have vanish : ∀ᶠ e in 𝓝[>] (0:ℝ), ev e (z e) (pencil A t).det = 0 := by
    filter_upwards [roots] with e he
    obtain ⟨v,nz,eq⟩ := he
    rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v,nz,?_⟩
    ext i
    rw [pencil,map_sub,Matrix.sub_mulVec,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
    simp only [RingHom.mapMatrix_apply,diagonal_map (map_zero _),Matrix.mulVec_diagonal]
    rw [Matrix.mulVec,dotProduct]
    specialize eq i
    cases g : t i <;> simpa [g] using eq
  obtain ⟨d,nz,root⟩ := extract (pencil_nonzero A t) l vanish
  have size := Size.det (pencil A t) (pencil_size A t h) b hn (by omega)
  have r := (den_bound nz q root).trans (size.coeff_bound d _)
  exact_mod_cast r
end FlatSign
