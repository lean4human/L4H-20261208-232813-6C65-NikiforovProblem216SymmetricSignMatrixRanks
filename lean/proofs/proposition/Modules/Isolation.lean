import FiniteSearch
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace FlatSign
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : Matrix ι ι ℝ} {t : ℝ} {w v : ι → ℝ}

theorem unique (s : B.IsSymm) (a : ∀ i j, B i j = 1 ∨ B i j = -1)
    (h : Law B t w) (g : Law B t v) : X B w = X B v := by
  let cost := fun i j => v i * (w j * (X B w i j - X B v i j)^2)
  have pos (i j) : 0 ≤ cost i j :=
    mul_nonneg (g.pos _).le (mul_nonneg (h.pos _).le (sq_nonneg _))
  have e : ∑ i, ∑ j, cost i j = 0 := by
    calc
      _ = ∑ i, v i * ((∑ j, w j * (X B v i j)^2) - t) := by
        apply sum_congr rfl
        intro i _
        calc
          _ = v i * ((∑ j, w j * (X B v i j)^2) +
              (∑ j, w j * (X B w i j * X B w i j)) -
              2*(∑ j, w j * (X B w i j * X B v i j))) := by
            rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
            unfold cost
            rw [← mul_sum]
            congr 1
            apply sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [across s a h h,across s a h g]; ring
      _ = 0 := by
        simp only [mul_sub,sum_sub_distrib,energy s a h g,← sum_mul,g.mass,one_mul,sub_self]
  ext i j
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => pos i j)).mp e i (mem_univ _)
  have cell := (sum_eq_zero_iff_of_nonneg (fun j _ => pos i j)).mp row j (mem_univ _)
  unfold cost at cell
  have ht := (mul_eq_zero.mp cell).resolve_left (g.pos i).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (h.pos j).ne'))

lemma unchanged {d : ι → ℝ} (ker : X B d = 0) (r : ℝ) :
    X B (w + r • d) = X B w := by
  unfold X at *
  rw [show diagonal (w+r • d) = diagonal w + diagonal (r • d) from (diagonal_add w (r • d)).symm, diagonal_smul, Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,ker,smul_zero,add_zero]

lemma unchanged_cubic {d : ι → ℝ} (ker : X B d = 0) (r : ℝ) :
    X B (w + r • d) * diagonal (w + r • d) * B = X B w * diagonal w * B := by
  have zero : X B w * diagonal d * B = 0 := by
    unfold X at *
    rw [Matrix.mul_assoc (B * diagonal w) B, Matrix.mul_assoc (B * diagonal w),
      ker,Matrix.mul_zero]
  rw [unchanged ker,
    show diagonal (w+r • d) = diagonal w + diagonal (r • d) from (diagonal_add w (r • d)).symm,
    diagonal_smul, Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,zero,
    smul_zero,add_zero]
end FlatSign

namespace FlatSign
open Matrix Finset
variable {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} {w v : Fin m → ℝ}

lemma rational_direction (s : B.IsSymm) (a : nikiforovIsSignMatrix B)
    (h : Law B t w) (g : Law B t v) (ne : w ≠ v) :
    ∃ d : Fin m → ℚ, (∃ i, 0 < d i) ∧ ∑ i, d i = 0 ∧ X B (fun i => d i) = 0 := by
  have hne : ∃ i, w i ≠ v i := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hi)
  refine ⟨fun j => f (w j - v j), ⟨i,by change 0 < f (w i - v i); rw [hf]; decide⟩,?_,?_⟩
  · rw [← map_sum,sum_sub_distrib,h.mass,g.mass,sub_self,map_zero]
  · have diff : X B (w-v) = 0 := by
      unfold X
      rw [show diagonal (w-v) = diagonal w - diagonal v from (diagonal_sub w v).symm,Matrix.mul_sub,Matrix.sub_mul]
      exact sub_eq_zero.mpr (unique s a h g)
    ext x y
    have eq := congrArg (fun C : Matrix (Fin m) (Fin m) ℝ => C x y) diff
    rw [X,mul_apply,Matrix.zero_apply] at eq
    simp only [mul_diagonal,Pi.sub_apply] at eq
    have z := congrArg f eq
    rw [map_sum,map_zero] at z
    have cast := congrArg (fun q : ℚ => (q:ℝ)) z
    rw [Rat.cast_sum,Rat.cast_zero] at cast
    rw [X,mul_apply,Matrix.zero_apply,← cast]
    apply sum_congr rfl
    intro j _
    rw [mul_diagonal]
    rcases a x j with l|l <;> rcases a j y with r|r <;> simp [l,r]
end FlatSign

namespace FlatSign
open Matrix Finset
def Feasible (k m : ℕ) : Prop :=
  ∃ (B : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℚ),
    B.IsSymm ∧ nikiforovIsSignMatrix B ∧ Law B (k:ℝ)⁻¹ (fun i => w i)

variable {n m : ℕ}
def freq (p : Fin n → Fin m) (i : Fin m) : ℚ :=
  ((univ.filter (fun j => p j = i)).card : ℚ) / n

lemma freq_pos (hn : 0 < n) {p : Fin n → Fin m} (hp : Function.Surjective p)
    (i : Fin m) : 0 < (freq p i : ℝ) := by
  obtain ⟨j,e⟩ := hp i
  have l : 0 < (univ.filter (fun x => p x = i)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  unfold freq
  positivity

lemma freq_sum (hn : 0 < n) (p : Fin n → Fin m) (f : Fin m → ℝ) :
    ∑ i, f (p i) = (n:ℝ) * ∑ j, (freq p j:ℝ) * f j := by
  rw [← Finset.sum_fiberwise' univ p f,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  simp only [freq,Rat.cast_div,Rat.cast_natCast]
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

lemma freq_mass (hn : 0 < n) (p : Fin n → Fin m) :
    ∑ i, (freq p i:ℝ) = 1 := by
  have e := freq_sum hn p (fun _ => 1)
  simp at e
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) (by simpa using e.symm)
end FlatSign

namespace FlatSign
open Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
theorem row_code (a : nikiforovIsSignMatrix A) :
    ∃ f : Fin n → (Fin A.rank → Bool), ∀ i j, f i = f j → A i = A j := by
  classical
  obtain ⟨κ,b,hb,span,ind⟩ := exists_linearIndependent' ℝ A.col
  let _ := Fintype.ofInjective b hb
  have card : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_cols,← span,finrank_span_eq_card ind]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun i x => decide (A i (b (e.symm x)) = 1),?_⟩
  intro i j eq
  have sub : ∀ v ∈ Submodule.span ℝ (Set.range (A.col ∘ b)), v i = v j := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨x,rfl⟩ := h
      have hx := congrFun eq (e x)
      change A i (b x) = A j (b x)
      simp only [Equiv.symm_apply_apply] at hx
      have same : A i (b x) = 1 ↔ A j (b x) = 1 := by simpa using hx
      by_cases l : A i (b x) = 1
      · exact l.trans (same.mp l).symm
      · exact ((a i (b x)).resolve_left l).trans ((a j (b x)).resolve_left (mt same.mpr l)).symm
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]
  rw [span] at sub
  funext l
  exact sub (A.col l) (Submodule.subset_span (Set.mem_range_self l))
end FlatSign

namespace FlatSign
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n k : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix ι ι ℝ} {w : ι → ℝ}
  {p : Fin n → ι}
def Distributed (p : Fin n → ι) (w : ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, ∑ i, f (p i) = (n:ℝ) * ∑ j, w j * f j

lemma square_entry (d : Distributed p w) (e : ∀ i j, A i j = B (p i) (p j))
    (i j : Fin n) : (A*A) i j = (n:ℝ)*X B w (p i) (p j) := by
  rw [mul_apply]
  simp_rw [e]
  rw [d (fun x => B (p i) x * B x (p j))]
  unfold X
  rw [mul_apply]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_diagonal]
  ring

lemma cube_entry (d : Distributed p w) (e : ∀ i j, A i j = B (p i) (p j))
    (i j : Fin n) : (A*(A*A)) i j = (n:ℝ)*n*(X B w * diagonal w * B) (p i) (p j) := by
  rw [← Matrix.mul_assoc,mul_apply]
  simp_rw [square_entry d e,e]
  rw [d (fun x => (n:ℝ)*X B w (p i) x * B x (p j)),mul_apply,mul_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_diagonal]
  ring

lemma collapse (hn : 0 < n) (hk : 0 < k) (hp : Function.Surjective p)
    (d : Distributed p w) (e : ∀ i j, A i j = B (p i) (p j)) :
    Cubic k A ↔ X B w * diagonal w * B = (k:ℝ)⁻¹ • B := by
  rw [eq_inv_smul_iff₀ (by positivity : (k:ℝ) ≠ 0)]
  have equiv (i j : Fin n) :
      ((k:ℝ) • (A*(A*A))) i j = (((n:ℝ)*n) • A) i j ↔
      ((k:ℝ) • (X B w * diagonal w * B)) (p i) (p j) = B (p i) (p j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,cube_entry d e,e]
    rw [mul_left_comm,mul_right_inj' (by positivity : (n:ℝ)*n ≠ 0)]
  constructor
  · intro c
    ext a b
    obtain ⟨i,rfl⟩ := hp a
    obtain ⟨j,rfl⟩ := hp b
    exact (equiv i j).mp (congrArg (fun D => D i j) c)
  · intro c
    ext i j
    exact (equiv i j).mpr (congrArg (fun D => D (p i) (p j)) c)
end FlatSign

namespace FlatSign
open Matrix
theorem compress {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (s : A.IsSymm)
    (a : nikiforovIsSignMatrix A) (r : A.rank = k) (c : Cubic k A) :
    ∃ m ≤ 2^k, Feasible k m := by
  classical
  obtain ⟨f,h⟩ := row_code a
  let m := Fintype.card (Set.range f)
  let u := Fintype.equivFin (Set.range f)
  let p : Fin n → Fin m := u ∘ Set.rangeFactorization f
  have hp : Function.Surjective p := u.surjective.comp Set.rangeFactorization_surjective
  let l := Function.surjInv hp
  have hl : ∀ i, p (l i) = i := Function.surjInv_eq hp
  have eq (i : Fin n) : A i = A (l (p i)) := by
    apply h
    exact congrArg Subtype.val (u.injective (hl (p i)).symm)
  let B := A.submatrix l l
  have e (i j : Fin n) : A i j = B (p i) (p j) := calc
    _ = A (l (p i)) j := congrFun (eq i) j
    _ = A j (l (p i)) := s.apply j _
    _ = A (l (p j)) (l (p i)) := congrFun (eq j) _
    _ = B (p i) (p j) := s.apply _ _
  refine ⟨m,?_,B,freq p,?_,fun i j => a _ _,freq_pos hn hp,freq_mass hn p,
    (collapse hn hk hp (freq_sum hn p) e).mp c⟩
  · have b := Fintype.card_le_of_injective (fun x : Set.range f => x.val) Subtype.val_injective
    simpa [m,Fintype.card_fun,r] using b
  · ext i j
    exact s.apply (l i) (l j)
end FlatSign

namespace FlatSign
open Matrix Finset
variable {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} {w d : Fin m → ℚ}
lemma slide (h : Law B t (fun i => w i)) (pos : ∃ i, 0 < d i)
    (zero : ∑ i, d i = 0) (ker : X B (fun i => d i) = 0) :
    ∃ u : Fin m → ℚ, (∀ i, 0 ≤ u i) ∧ (∃ i, u i = 0) ∧
      (∑ i, (u i:ℝ)) = 1 ∧ X B (fun i => u i) * diagonal (fun i => (u i:ℝ)) * B = t • B := by
  let S := univ.filter (fun i => 0 < d i)
  obtain ⟨x,hx⟩ := pos
  obtain ⟨i,hi,least⟩ := exists_min_image S (fun i => w i / d i)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have di := (mem_filter.mp hi).2
  have pw (j) : 0 < w j := by exact_mod_cast h.pos j
  let r := w i / d i
  have pr : 0 < r := div_pos (pw i) di
  refine ⟨fun j => w j - r*d j,?_,⟨i,sub_eq_zero.mpr (div_mul_cancel₀ _ di.ne').symm⟩,?_,?_⟩
  · intro j
    apply sub_nonneg.mpr
    by_cases dj : 0 < d j
    · exact (le_div_iff₀ dj).mp (least _ (mem_filter.mpr ⟨mem_univ _,dj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos pr.le (le_of_not_gt dj)).trans (pw j).le
  · simp only [Rat.cast_sub,Rat.cast_mul,sum_sub_distrib,← mul_sum,← Rat.cast_sum,zero]
    simpa only [Rat.cast_sum,Rat.cast_zero,mul_zero,sub_zero] using h.mass
  · have eq : (fun j => ((w j - r*d j:ℚ):ℝ)) =
        (fun j => (w j:ℝ)) + (-(r:ℝ)) • (fun j => (d j:ℝ)) := by
      funext j
      simp [sub_eq_add_neg]
    rw [eq,unchanged_cubic ker]
    exact h.flat
end FlatSign

namespace FlatSign
open Matrix Finset
variable {m k : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}

lemma delete (s : B.IsSymm) (a : nikiforovIsSignMatrix B)
    {u : Fin m → ℚ} (nonneg : ∀ i, 0 ≤ u i) (zero : ∃ i, u i = 0)
    (mass : (∑ i, (u i:ℝ)) = 1)
    (flat : X B (fun i => u i) * diagonal (fun i => (u i:ℝ)) * B = (k:ℝ)⁻¹ • B) :
    ∃ n < m, Feasible k n := by
  let S := univ.filter (fun i => u i ≠ 0)
  let n := S.card
  let e := S.equivFin
  let p : Fin n → Fin m := fun i => (e.symm i).val
  have small : n < m := by
    obtain ⟨i,hi⟩ := zero
    have proper : S ⊂ univ := ⟨subset_univ _,fun h => (mem_filter.mp (h (mem_univ i))).2 hi⟩
    simpa [n] using card_lt_card proper
  have cut (f : Fin m → ℝ) (h : ∀ i, u i = 0 → f i = 0) :
      ∑ j, f (p j) = ∑ i, f i := by
    calc
      _ = ∑ i : S, f i.val := Equiv.sum_comp e.symm (fun i => f i.val)
      _ = ∑ i ∈ S, f i := sum_coe_sort S f
      _ = ∑ i, f i := sum_subset (subset_univ _) (by
        intro i _ ni
        exact h i (by simpa [S] using ni))
  let C := B.submatrix p p
  let v := fun i => (u (p i):ℝ)
  have entry (i j) : X C v i j = X B (fun i => u i) (p i) (p j) := by
    rw [X,X,mul_apply,mul_apply]
    simp only [mul_diagonal]
    exact cut (fun x => B (p i) x * u x * B x (p j)) (by intro x hx; simp [hx])
  refine ⟨n,small,C,fun i => u (p i),?_,fun i j => a _ _,?_,?_,?_⟩
  · ext i j
    exact s.apply _ _
  · intro i
    have h : u (p i) ≠ 0 := (mem_filter.mp (e.symm i).property).2
    exact_mod_cast lt_of_le_of_ne (nonneg (p i)) (Ne.symm h)
  · exact (cut (fun x => u x) (by intro x hx; simp [hx])).trans mass
  · ext i j
    change (X C v * diagonal v * C) i j = ((k:ℝ)⁻¹ • B) (p i) (p j)
    rw [← flat,mul_apply,mul_apply]
    simp only [mul_diagonal,entry]
    exact cut (fun x => X B (fun l => u l) (p i) x * u x * B x (p j))
      (by intro x hx; simp [hx])
end FlatSign

namespace FlatSign
open Matrix
theorem minimal {k : ℕ} (hk : 0 < k) (h : nikiforovInSk k) :
    ∃ m ≤ 2^k, ∃ (B : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℚ),
      B.IsSymm ∧ nikiforovIsSignMatrix B ∧ Law B (k:ℝ)⁻¹ (fun i => w i) ∧
      ∀ v, Law B (k:ℝ)⁻¹ v → (fun i => (w i:ℝ)) = v := by
  classical
  obtain ⟨n,A,s,a,r,u,hu,p⟩ := h
  have hn := hk.trans_le (r ▸ A.rank_le_width : k ≤ n)
  obtain ⟨l,limit,witness⟩ := compress hn hk s a r (spectral_forward hk s a r hu p)
  have exists_m : ∃ m, Feasible k m := ⟨l,witness⟩
  obtain ⟨B,w,sB,aB,hB⟩ := Nat.find_spec exists_m
  refine ⟨Nat.find exists_m,(Nat.find_min' exists_m witness).trans limit,B,w,sB,aB,hB,?_⟩
  intro v g
  by_contra ne
  obtain ⟨d,pd,sum,ker⟩ := rational_direction sB aB hB g ne
  obtain ⟨z,nz,zero,mass,flat⟩ := slide hB pd sum ker
  obtain ⟨j,small,feas⟩ := delete sB aB nz zero mass flat
  exact Nat.find_min exists_m small feas
end FlatSign

namespace FlatSign
open Matrix Finset
variable {n m k : ℕ}
lemma integer_count (w : ℚ) (pos : 0 < (w:ℝ)) (div : w.den ∣ n) :
    ∃ c : ℕ, (c:ℝ) = (n:ℝ)*w := by
  obtain ⟨b,rfl⟩ := div
  have hp : 0 < w := by exact_mod_cast pos
  have nn : 0 ≤ w.num := (Rat.num_pos.mpr hp).le
  refine ⟨b*w.num.toNat,?_⟩
  rw [Nat.cast_mul, Nat.cast_mul,← Int.cast_natCast w.num.toNat,Int.toNat_of_nonneg nn,
    Rat.cast_def]
  have z : (w.den:ℝ) ≠ 0 := by exact_mod_cast w.den_ne_zero
  field_simp

lemma repeat_rows (w : Fin m → ℚ) (pos : ∀ i, 0 < (w i:ℝ))
    (mass : ∑ i, (w i:ℝ) = 1) (hn : 0 < n) (div : ∀ i, (w i).den ∣ n) :
    ∃ p : Fin n → Fin m, Function.Surjective p ∧ Distributed p (fun i => w i) := by
  choose c hc using fun i => integer_count _ (pos i) (div i)
  have l : ∀ i, 0 < c i := by
    intro i
    have e : (0:ℝ) < c i := by rw [hc]; exact mul_pos (by positivity) (pos _)
    exact_mod_cast e
  have ct : ∑ i, c i = n := by
    have v : ∑ i, (c i:ℝ) = n := by simp_rw [hc,← mul_sum,mass,mul_one]
    exact_mod_cast v
  have card : Fintype.card (Σ i, Fin (c i)) = n := by simp [Fintype.card_sigma,ct]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun i => (e.symm i).1,?_,?_⟩
  · intro i
    exact ⟨e ⟨i,⟨0,l i⟩⟩,by simp⟩
  · intro f
    rw [Equiv.sum_comp e.symm (fun x => f x.1),Fintype.sum_sigma,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [hc,mul_assoc]

theorem expand {B : Matrix (Fin m) (Fin m) ℝ} {w : Fin m → ℚ}
    (hk : 0 < k) (s : B.IsSymm) (a : nikiforovIsSignMatrix B)
    (h : Law B (k:ℝ)⁻¹ (fun i => w i))
    (bound : (∏ i, (w i).den) ≤ cutoff k) : Bounded k := by
  let r := ∏ i, (w i).den
  have pos : 0 < r := prod_pos fun i _ => (w i).den_pos
  obtain ⟨p,hp,d⟩ := repeat_rows w h.pos h.mass pos
    (fun i => dvd_prod_of_mem (fun j => (w j).den) (mem_univ i))
  refine ⟨r,pos,bound,B.submatrix p p,?_,fun i j => a _ _,?_⟩
  · ext i j
    exact s.apply _ _
  · exact (collapse pos hk hp d (fun i j => rfl)).mpr h.flat
end FlatSign

namespace FlatSign
open Matrix
def HeightClaim : Prop :=
  ∀ k m : ℕ, 0 < k → m ≤ 2^k → ∀ (B : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℚ),
    B.IsSymm → nikiforovIsSignMatrix B → Law B (k:ℝ)⁻¹ (fun i => w i) →
    (∀ v, Law B (k:ℝ)⁻¹ v → (fun i => (w i:ℝ)) = v) →
    ∀ i, (w i).den ≤ H k (2^k)

theorem sufficient (hh : HeightClaim) : (∃ classify : ℕ → Bool, Computable classify ∧ ∀ k : ℕ, 0 < k → (classify k = true ↔ nikiforovInSk k)) := by
  refine ⟨classify,classifier,?_⟩
  intro k hk
  refine ⟨sound hk,?_⟩
  intro h
  obtain ⟨m,hm,B,w,s,a,f,g⟩ := minimal hk h
  apply (classification hk).mpr
  refine expand hk s a f ?_
  have p : 0 < H k (2^k) := by unfold H M; positivity
  calc
    _ ≤ ∏ _i : Fin m, H k (2^k) :=
      Finset.prod_le_prod fun i _ => hh k m hk hm B w s a f g i
    _ = H k (2^k) ^ m := by simp
    _ ≤ cutoff k := Nat.pow_le_pow_right p hm
end FlatSign
