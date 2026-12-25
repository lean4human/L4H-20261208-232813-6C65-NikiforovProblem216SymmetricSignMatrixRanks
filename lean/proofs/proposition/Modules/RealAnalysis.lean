import FiniteSearch
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact
import Isolation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace FlatSign
open Filter Topology
variable {E : Type} [TopologicalSpace E] {w : E} {F G : E → ℝ}

theorem perturb (hF : Continuous F) (hG : Continuous G)
    (pF : ∀ x, 0 ≤ F x) (pG : ∀ x, 0 ≤ G x)
    (fw : F w = 0) {S : Set E} (c : IsCompact S) (nb : S ∈ 𝓝 w)
    (uniq : ∀ x ∈ S, F x = 0 → x = w) :
    ∃ u : ℝ → E, Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) ∧
      ∀ᶠ e in 𝓝[>] (0:ℝ), IsLocalMin (fun x => F x + e * G x) (u e) := by
  have hw := mem_of_mem_nhds nb
  have att (e : ℝ) : ∃ y ∈ S, IsMinOn (fun x => F x + e * G x) S y :=
    c.exists_isMinOn ⟨w,hw⟩ (hF.add (continuous_const.mul hG)).continuousOn
  choose u hu hm using att
  have lim : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := by
    apply c.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu)
    intro x hx he
    apply uniq x hx
    by_contra nz
    have p := lt_of_le_of_ne (pF x) (Ne.symm nz)
    have f := he.frequently (hF.continuousAt.eventually (Ioi_mem_nhds (half_lt_self p)))
    have t : Tendsto (fun e : ℝ => e * G w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have t0 : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using t0.mul (tendsto_const_nhds (x:=G w))
    obtain ⟨e,h1,h2,h3⟩ := (f.and_eventually ((t.eventually
      (Iio_mem_nhds (half_pos p))).and self_mem_nhdsWithin)).exists
    have l : F (u e) + e * G (u e) ≤ F w + e * G w := hm e hw
    rw [fw] at l
    have z := mul_nonneg (le_of_lt (show 0 < e from h3)) (pG (u e))
    change F x / 2 < F (u e) at h1
    change e * G w < F x / 2 at h2
    linarith
  refine ⟨u,lim,?_⟩
  filter_upwards [lim.eventually (eventually_eventually_nhds.mpr nb)] with e he
  exact (hm e).isLocalMin he
end FlatSign

namespace FlatSign
variable {m : ℕ}
abbrev Point (m : ℕ) := Fin m → ℝ
inductive Formula (m : ℕ) : ℕ → ℕ → (Point m → ℝ) → Prop
| const (c : ℤ) : Formula m 0 c.natAbs (fun _ => (c:ℝ))
| coord (i : Fin m) : Formula m 1 1 (fun x => x i)
| neg {d b f} : Formula m d b f → Formula m d b (fun x => - f x)
| add {d b c f g} : Formula m d b f → Formula m d c g → Formula m d (b+c) (fun x => f x + g x)
| mul {d e b c f g} : Formula m d b f → Formula m e c g →
    Formula m (d+e) (b*c) (fun x => f x * g x)
| mono {d e b c f} : Formula m d b f → d ≤ e → b ≤ c → Formula m e c f

namespace Formula
variable {d b : ℕ} {f : Point m → ℝ}
lemma cont (h : Formula m d b f) : Continuous f := by
  induction h with
  | const => exact continuous_const
  | coord => exact continuous_apply _
  | neg _ ih => exact ih.neg
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | mono _ _ _ ih => exact ih

lemma zero (m d b : ℕ) : Formula m d b (fun _ => 0) := by
  simpa using (Formula.const (m:=m) 0).mono (Nat.zero_le d) (show (0:ℤ).natAbs ≤ b from Nat.zero_le _)

lemma sign {c : ℝ} (h : c = 1 ∨ c = -1) : Formula m 0 1 (fun _ => c) := by
  rcases h with rfl|rfl
  · simpa using Formula.const (m:=m) 1
  · simpa using Formula.const (m:=m) (-1)

lemma total {ι : Type} (s : Finset ι) {g : ι → Point m → ℝ}
    (h : ∀ i, Formula m d b (g i)) : Formula m d (s.card*b) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m d 0
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,add_mul,one_mul]
    rw [add_comm (s.card*b)]
    exact (h i).add ih
end Formula
end FlatSign

namespace FlatSign
open Matrix Finset
variable {m : ℕ}
noncomputable def residual (B : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (i j : Fin m)
    (x : Point m) : ℝ :=
  (k:ℝ) * ((X B x * diagonal x * B) i j) - B i j
noncomputable def cost (B : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (x : Point m) :=
  ((∑ i, x i) - 1)^2 + ∑ i, ∑ j, residual B k i j x ^ 2

variable {B : Matrix (Fin m) (Fin m) ℝ} {k : ℕ}
lemma residual_formula (a : nikiforovIsSignMatrix B) (i j : Fin m) :
    Formula m 2 (k*m^2+1) (residual B k i j) := by
  have h (u v : Fin m) : Formula m 1 m (fun x => X B x u v) := by
    have t := Formula.total univ (fun l => ((Formula.sign (m:=m) (a u l)).mul
      (Formula.coord l)).mul (Formula.sign (a l v)))
    simp only [card_univ,Fintype.card_fin,mul_one] at t
    unfold X
    conv => arg 4; ext x; rw [mul_apply]
    simp only [mul_diagonal]
    exact t
  have t := Formula.total univ (fun l => ((h i l).mul (Formula.coord l)).mul (Formula.sign (a l j)))
  simp only [card_univ,Fintype.card_fin,mul_one,← sq] at t
  have e : Formula m 0 k (fun _ => (k:ℝ)) := by simpa using Formula.const (m:=m) (k:ℤ)
  have b := (e.mul t).add ((Formula.sign (a i j)).neg.mono (show 0 ≤ 2 by decide) le_rfl)
  unfold residual
  conv => arg 4; ext x; rw [mul_apply,sub_eq_add_neg]
  simp only [mul_diagonal]
  exact b

lemma cost_formula (a : nikiforovIsSignMatrix B) :
    Formula m 4 (L k m) (cost B k) := by
  have s := Formula.total univ (fun i : Fin m => Formula.coord i)
  simp only [card_univ,Fintype.card_fin,mul_one] at s
  have c := s.add ((Formula.sign (Or.inl (rfl : (1:ℝ) = 1))).neg.mono (by decide) le_rfl)
  have t := Formula.total univ (fun i => Formula.total univ (fun j =>
    (residual_formula (k:=k) a i j).mul (residual_formula (k:=k) a i j)))
  simp only [card_univ,Fintype.card_fin,← mul_assoc] at t
  have u := ((c.mul c).mono (show 1+1 ≤ 4 by decide) le_rfl).add t
  unfold cost
  simpa only [L,sq,sub_eq_add_neg,mul_assoc] using u

lemma cost_pos (B : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (x : Point m) : 0 ≤ cost B k x := by
  unfold cost
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
end FlatSign

namespace FlatSign
open Matrix Finset
variable {m k : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} {x : Point m}
lemma cost_zero (hk : 0 < k) (p : ∀ i, 0 < x i) :
    cost B k x = 0 ↔ Law B (k:ℝ)⁻¹ x := by
  have nn (i : Fin m) (_ : i ∈ univ) : 0 ≤ ∑ j, residual B k i j x ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [cost,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sum_nonneg nn),
    sq_eq_zero_iff,sub_eq_zero,sum_eq_zero_iff_of_nonneg nn]
  simp only [mem_univ,forall_true_left,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff,residual,sub_eq_zero]
  constructor
  · rintro ⟨mass,flat⟩
    refine ⟨p,mass,?_⟩
    rw [eq_inv_smul_iff₀ (by positivity : (k:ℝ) ≠ 0)]
    ext i j
    exact flat i j
  · intro law
    have g := law.flat
    rw [eq_inv_smul_iff₀ (by positivity : (k:ℝ) ≠ 0)] at g
    exact ⟨law.mass,fun i j => congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) g⟩
end FlatSign

namespace FlatSign
variable {m : ℕ}
noncomputable def line (x : Point m) (i : Fin m) (t : ℝ) : Point m :=
  fun j => x j + t * (if j = i then 1 else 0)
@[simp] lemma line_zero (x : Point m) (i : Fin m) : line x i 0 = x := by
  funext j
  simp [line]

def Diff (i : Fin m) (f g : Point m → ℝ) :=
  ∀ x, HasDerivAt (fun t => f (line x i t)) (g x) 0

theorem Formula.diff {d b : ℕ} {f : Point m → ℝ} (h : Formula m d b f) (i : Fin m) :
    ∃ g, Formula m d (d*b) g ∧ Diff i f g := by
  induction h with
  | const c =>
    exact ⟨_,Formula.zero _ _ _,fun _ => hasDerivAt_const _ _⟩
  | coord j =>
    refine ⟨fun _ => if j = i then 1 else 0,?_,?_⟩
    · by_cases l : j = i
      · simp only [l,ite_true]
        exact (Formula.sign (Or.inl rfl)).mono (by decide) (by decide)
      · simp only [l,ite_false]; exact Formula.zero _ _ _
    · intro x
      simpa only [line,one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const
        (if j = i then (1:ℝ) else 0)).const_add (x j))
  | neg _ ih =>
    obtain ⟨g,hg,dg⟩ := ih
    exact ⟨_,hg.neg,fun x => (dg x).neg⟩
  | add _ _ ih ig =>
    obtain ⟨u,hu,du⟩ := ih
    obtain ⟨v,hv,dv⟩ := ig
    rw [mul_add]
    exact ⟨_,hu.add hv,fun x => (du x).add (dv x)⟩
  | mul a b ih ig =>
    obtain ⟨u,hu,du⟩ := ih
    obtain ⟨v,hv,dv⟩ := ig
    refine ⟨_,((hu.mul b).add (a.mul hv)).mono le_rfl (by apply le_of_eq; ring),?_⟩
    intro x
    simpa only [line_zero] using! (du x).mul (dv x)
  | mono _ l r ih =>
    obtain ⟨g,hg,dg⟩ := ih
    exact ⟨_,hg.mono l (Nat.mul_le_mul l r),dg⟩
end FlatSign

namespace FlatSign
open Filter Topology Finset
variable {m : ℕ}
noncomputable def penalty (x : Point m) := ∑ j, x j ^ 6 * (6:ℝ)⁻¹
lemma penalty_diff (i : Fin m) : Diff i penalty (fun x => x i ^ 5) := by
  intro x
  have h (j : Fin m) : HasDerivAt (fun t => (line x i t j)^6 * (6:ℝ)⁻¹)
      (if j = i then x i ^ 5 else 0) 0 := by
    by_cases l : j = i
    · subst j
      have a : HasDerivAt (fun t : ℝ => x i + t) 1 0 :=
        (hasDerivAt_id' (0:ℝ)).const_add _
      convert ((a.pow 6).mul_const (6:ℝ)⁻¹) using 1
      · simp [line]
      · norm_num; ring
    · simpa [line,l] using hasDerivAt_const (0:ℝ) (x j ^ 6 * (6:ℝ)⁻¹)
  simpa [penalty] using (HasDerivAt.fun_sum (u:=univ) (fun j _ => h j))

lemma stationary {x : Point m} {F G : Point m → ℝ} {i : Fin m} (d : Diff i F G)
    {e : ℝ} (minim : IsLocalMin (fun y => F y + e * penalty y) x) :
    e * x i ^ 5 = - G x := by
  have c : Continuous (line x i) := by unfold line; fun_prop
  have l : IsLocalMin (fun t => F (line x i t) + e * penalty (line x i t)) 0 := by
    have t : Tendsto (line x i) (𝓝 0) (𝓝 x) := by simpa using c.continuousAt (x:=0) |>.tendsto
    change ∀ᶠ y in 𝓝 x, F x + e * penalty x ≤ F y + e * penalty y at minim
    change ∀ᶠ t in 𝓝 (0:ℝ), _ ≤ _
    simp only [line_zero]
    exact t.eventually minim
  have v := (d x).add (((penalty_diff i) x).const_mul e)
  have r := v.deriv.symm.trans l.deriv_eq_zero
  linarith
end FlatSign
