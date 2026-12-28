import RealAnalysis
import FiniteSearch
import Elimination

namespace FlatSign
open Finset
abbrev Exps (m : ℕ) := Fin m → ℕ
def weight {m : ℕ} (a : Exps m) : ℕ := ∑ i, a i
abbrev Idx (m : ℕ) := {a : Exps m // weight a ≤ 4*m+1}
variable {m : ℕ}

lemma val_le (a : Idx m) (i : Fin m) : a.val i < 4*m+2 := by
  have l : a.val i ≤ weight a.val := single_le_sum (f:=a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Nat.lt_succ_of_le (l.trans a.property)

def indexCode (a : Idx m) (i : Fin m) : Fin (4*m+2) := ⟨a.val i,val_le a i⟩
lemma code_injective : Function.Injective (indexCode (m:=m)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

noncomputable instance indexFintype (m : ℕ) : Fintype (Idx m) := Fintype.ofInjective indexCode code_injective

lemma card_index : Fintype.card (Idx m) ≤ M m := by
  simpa [M,Fintype.card_fun] using Fintype.card_le_of_injective (indexCode (m:=m)) code_injective

lemma top_index (a : Idx m) (h : weight a.val = 4*m+1) : ∃ i, 5 ≤ a.val i := by
  by_contra! u
  have z : weight a.val ≤ ∑ _ : Fin m, 4 := sum_le_sum fun i _ => by have := u i; omega
  simp at z
  omega

noncomputable def mon (x : Point m) (a : Exps m) := ∏ i, x i ^ a i

lemma mon_add (x : Point m) (a b : Exps m) : mon x (a+b) = mon x a * mon x b := by
  simp [mon,pow_add,prod_mul_distrib]
lemma weight_add (a b : Exps m) : weight (a+b) = weight a + weight b := by
  simp [weight,sum_add_distrib]
lemma mon_single (x : Point m) (i : Fin m) (n : ℕ) :
    mon x (Pi.single i n) = x i ^ n := by
  unfold mon
  rw [prod_eq_single i]
  · simp
  · intro j _ ne; simp [Pi.single_eq_of_ne ne]
  · simp
lemma weight_single (i : Fin m) (n : ℕ) : weight (Pi.single i n) = n := by
  simp [weight,Pi.single_apply]
end FlatSign

namespace FlatSign
open Finset
variable {m : ℕ}
def Rep (b : ℕ) (f : Point m → ℝ) :=
  ∃ c : Idx m → ℤ, (∀ i, (c i).natAbs ≤ b) ∧
    ∀ x, f x = ∑ i, (c i:ℝ) * mon x i.val

lemma rep_mon (a : Exps m) (h : weight a ≤ 4*m+1) : Rep 1 (fun x => mon x a) := by
  classical
  refine ⟨fun i => if i = ⟨a,h⟩ then 1 else 0,?_,?_⟩
  · intro i; dsimp only; split <;> decide
  · intro x
    simp

variable {b c : ℕ} {f g : Point m → ℝ}
lemma Rep.mono (u : Rep b f) (l : b ≤ c) : Rep c f := by
  obtain ⟨v,h,e⟩ := u
  exact ⟨v,fun i => (h i).trans l,e⟩
lemma Rep.neg (u : Rep b f) : Rep b (fun x => - f x) := by
  obtain ⟨v,h,e⟩ := u
  exact ⟨fun i => -v i,fun i => by simpa using h i,fun x => by simp [e]⟩
lemma Rep.add (u : Rep b f) (v : Rep c g) : Rep (b+c) (fun x => f x + g x) := by
  obtain ⟨r,h,e⟩ := u
  obtain ⟨s,l,t⟩ := v
  refine ⟨fun i => r i+s i,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i) (l i)),?_⟩
  intro x
  simp [add_mul,sum_add_distrib,e,t]
lemma Rep.scale (u : Rep b f) (a : ℤ) : Rep (a.natAbs*b) (fun x => (a:ℝ)*f x) := by
  obtain ⟨v,h,e⟩ := u
  refine ⟨fun i => a*v i,fun i => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (h i),?_⟩
  intro x
  simp [e,mul_sum,mul_assoc]

theorem Formula.rep_aux {d : ℕ} (h : Formula m d b f)
    (r : ∀ a : Exps m, weight a ≤ d → Rep c (fun x => mon x a * g x)) :
    Rep (b*c) (fun x => f x * g x) := by
  induction h generalizing c g with
  | const v =>
    have t := r 0 (by simp [weight])
    simp [mon] at t
    exact t.scale v
  | coord i =>
    simpa [mon_single,weight_single] using r (Pi.single i 1) (by simp [weight_single])
  | neg _ ih =>
    simpa [neg_mul] using (ih r).neg
  | add _ _ ih ig =>
    simpa [add_mul] using (ih r).add (ig r)
  | @mul d e b a f u _ _ ih ig =>
    rw [mul_assoc]
    simp only [mul_assoc]
    apply ih
    intro p hp
    have q : Rep (a*c) (fun x => u x * (mon x p * g x)) := by
      apply ig
      intro l hl
      simpa only [mon_add,mul_assoc] using r (l+p) (by rw [weight_add]; omega)
    convert q using 1; funext x; ring
  | mono _ l z ih =>
    exact (ih (fun a h => r a (h.trans l))).mono (Nat.mul_le_mul_right _ z)
end FlatSign

namespace FlatSign
variable {m b : ℕ}

lemma make_row (G : Fin m → Point m → ℝ) (h : ∀ i, Formula m 4 b (G i))
    (j : Fin m) (a : Idx m) :
    ∃ c : Idx m → ℤ, (∀ i, (c i).natAbs ≤ b+1) ∧
      ∀ (x : Point m) (e : ℝ), (∀ i, e * x i ^ 5 = - G i x) →
        (if weight a.val = 4*m+1 then e else x j) * mon x a.val =
          ∑ i, (c i:ℝ) * mon x i.val := by
  by_cases l : weight a.val = 4*m+1
  · obtain ⟨i,hi⟩ := top_index a l
    let p : Exps m := Pi.single i 5
    have pe : p ≤ a.val := by
      intro v
      by_cases vi : v = i
      · subst v; simpa [p] using hi
      · simp [p,Pi.single_eq_of_ne vi]
    let r := a.val - p
    have re : r+p = a.val := by funext v; exact Nat.sub_add_cancel (pe v)
    have wr : weight r + 5 = 4*m+1 := by
      rw [← weight_single i 5,← weight_add]
      exact (congrArg weight re).trans l
    have t : Rep (b*1) (fun x => G i x * mon x r) := by
      apply (h i).rep_aux
      intro u hu
      simp_rw [← mon_add]
      exact rep_mon _ (by rw [weight_add]; omega)
    obtain ⟨c,hc,eq⟩ := t.neg.mono (show b*1 ≤ b+1 by omega)
    refine ⟨c,hc,?_⟩
    intro x e g
    simp only [l,ite_true,← eq]
    rw [← re,mon_add,show mon x p = x i ^ 5 from mon_single x i 5]
    rw [mul_comm (mon x r),← mul_assoc,g]
    ring
  · have small : weight a.val < 4*m+1 := lt_of_le_of_ne a.property l
    have t := rep_mon (Pi.single j 1 + a.val)
      (by rw [weight_add,weight_single]; omega)
    obtain ⟨c,hc,eq⟩ := t.mono (show 1 ≤ b+1 by omega)
    refine ⟨c,hc,?_⟩
    intro x e _
    simp only [l,ite_false,← eq,mon_add,mon_single,pow_one]
end FlatSign

namespace FlatSign
open Filter Topology Finset Matrix

lemma coordinate {m k : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    {w : Fin m → ℚ} (hk : 0 < k) (a : nikiforovIsSignMatrix B)
    (f : Law B (k:ℝ)⁻¹ (fun i => w i))
    (g : ∀ v, Law B (k:ℝ)⁻¹ v → (fun i => (w i:ℝ)) = v)
    (j : Fin m) : (w j).den ≤ H k m := by
  classical
  let v := fun i => (w i:ℝ)
  have op : IsOpen {x : Point m | ∀ i, 0 < x i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨S,hS,hw,sub⟩ := exists_compact_subset (x:=v) op f.pos
  have cont : Continuous (penalty (m:=m)) := by unfold penalty; fun_prop
  have nn (x : Point m) : 0 ≤ penalty x := sum_nonneg fun _ _ => by positivity
  have uniq (x : Point m) (hx : x ∈ S) (z : cost B k x = 0) : x = v :=
    (g _ ((cost_zero hk (sub hx)).mp z)).symm
  have cf := cost_formula (k:=k) a
  obtain ⟨u,lim,minim⟩ := perturb cf.cont cont (cost_pos B k) nn
    ((cost_zero hk f.pos).mpr f) hS (mem_interior_iff_mem_nhds.mp hw) uniq
  choose G hg dg using cf.diff
  choose A ha eq using make_row G hg j
  let t : Idx m → Bool := fun i => decide (weight i.val = 4*m+1)
  let R : Matrix (Idx m) (Idx m) ℤ := Matrix.of A
  have hz : Tendsto (fun e => u e j) (𝓝[>] 0) (𝓝 (w j:ℝ)) :=
    (continuous_apply j).continuousAt.tendsto.comp lim
  unfold H
  rw [show 4*L k m+2 = 1+(4*L k m+1) by omega]
  apply eliminate R t ha card_index (by unfold M; positivity) hz
  filter_upwards [minim] with e he
  refine ⟨fun i => mon (u e) i.val,?_,?_⟩
  · intro z
    have h := congrFun z (⟨0,by simp [weight]⟩ : Idx m)
    simp [mon] at h
  · intro i
    simpa [t,R] using eq i (u e) e (fun l => stationary (dg l) he)
end FlatSign

namespace FlatSign
lemma height_mono {m n : ℕ} (k : ℕ) (mn : m ≤ n) : H k m ≤ H k n := by
  have l : L k m ≤ L k n := by
    unfold L
    gcongr
  have e : M m ≤ M n := by
    unfold M
    apply (Nat.pow_le_pow_left (show 4*m+2 ≤ 4*n+2 by omega) m).trans
    exact Nat.pow_le_pow_right (by omega) mn
  unfold H
  apply (Nat.pow_le_pow_left (show M m*(4*L k m+2) ≤ M n*(4*L k n+2) by gcongr) _).trans
  exact Nat.pow_le_pow_right (by unfold M; positivity) e

theorem height : HeightClaim := by
  intro k m hk hm B w _ a f g i
  exact (coordinate hk a f g i).trans (height_mono _ hm)
end FlatSign
