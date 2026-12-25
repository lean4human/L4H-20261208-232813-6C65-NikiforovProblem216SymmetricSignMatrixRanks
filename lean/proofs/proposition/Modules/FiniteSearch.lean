import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace FlatSign
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def X (B : Matrix ι ι ℝ) (w : ι → ℝ) := B * diagonal w * B
structure Law (B : Matrix ι ι ℝ) (t : ℝ) (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1
  flat : X B w * diagonal w * B = t • B

variable {B : Matrix ι ι ℝ} {t : ℝ} {w v : ι → ℝ}
lemma diag_one (s : B.IsSymm) (a : ∀ i j, B i j = 1 ∨ B i j = -1)
    (h : Law B t w) (i : ι) : X B w i i = 1 := by
  unfold X
  rw [mul_apply,← h.mass]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal,s.apply j i]
  rcases a j i with e|e <;> rw [e] <;> ring

lemma across (s : B.IsSymm) (a : ∀ i j, B i j = 1 ∨ B i j = -1)
    (h : Law B t w) (g : Law B t v) (i : ι) :
    ∑ j, w j * (X B w i j * X B v i j) = t := by
  have sym : (X B v).IsSymm := by
    unfold IsSymm X
    rw [transpose_mul,transpose_mul,diagonal_transpose,s.eq,mul_assoc]
  have eq : X B w * diagonal w * X B v = t • X B v := by
    change X B w * diagonal w * (B * diagonal v * B) = t • (B * diagonal v * B)
    rw [← mul_assoc,← mul_assoc,h.flat,Matrix.smul_mul,Matrix.smul_mul]
  calc
    _ = (X B w * diagonal w * X B v) i i := by
      rw [mul_apply]
      apply sum_congr rfl
      intro j _
      rw [mul_diagonal,sym.apply j i]; ring
    _ = t := by rw [eq,Matrix.smul_apply,diag_one s a g,smul_eq_mul,mul_one]

lemma energy (s : B.IsSymm) (a : ∀ i j, B i j = 1 ∨ B i j = -1)
    (h : Law B t w) (g : Law B t v) :
    ∑ i, v i * ∑ j, w j * (X B v i j)^2 = t := by
  have sym : (X B v).IsSymm := by
    unfold IsSymm X
    rw [transpose_mul,transpose_mul,diagonal_transpose,s.eq,mul_assoc]
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, w j * t := by
      apply sum_congr rfl
      intro j _
      conv => rhs; rw [← across s a g g j,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sym.apply i j]; ring
    _ = t := by rw [← sum_mul,h.mass,one_mul]
end FlatSign


namespace FlatSign
open Primrec Finset
variable {α : Type} [Primcodable α]

theorem powerPR : Primrec₂ (fun x y : ℕ => x^y) := by
  have step : Primrec₂ (fun x : ℕ => fun p : ℕ × ℕ => p.2*x) :=
    (nat_mul.comp (snd.comp snd) fst).to₂
  apply (Primrec.nat_rec (const 1) step).of_eq
  intro x y
  induction y with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih]

theorem sumPR {f : α → ℕ} {g : α → ℕ → ℕ} (hf : Primrec f)
    (hg : Primrec (fun p : α × ℕ => g p.1 p.2)) :
    Primrec (fun a => ∑ i ∈ range (f a), g a i) := by
  have step : Primrec₂ (fun x : α => fun p : ℕ × ℕ => p.2 + g x p.1) :=
    (nat_add.comp (snd.comp snd) (hg.comp (fst.pair (fst.comp snd)))).to₂
  apply (Primrec.nat_rec' hf (const 0) step).of_eq
  intro x
  generalize f x = n
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ,ih]

def each (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i v => v && f i) n
def someVal (n : ℕ) (f : ℕ → Bool) : Bool := !(each n fun i => !(f i))

theorem allPR {f : α → ℕ} {g : α → ℕ → Bool} (hf : Primrec f)
    (hg : Primrec (fun p : α × ℕ => g p.1 p.2)) :
    Primrec (fun a => each (f a) (g a)) :=
  Primrec.nat_rec' hf (const true)
    ((Primrec.and.comp (snd.comp snd) (hg.comp (fst.pair (fst.comp snd)))).to₂)
theorem anyPR {f : α → ℕ} {g : α → ℕ → Bool} (hf : Primrec f)
    (hg : Primrec (fun p : α × ℕ => g p.1 p.2)) :
    Primrec (fun a => someVal (f a) (g a)) :=
  Primrec.not.comp (allPR (g:=fun a i => !(g a i)) hf (Primrec.not.comp hg))

theorem each_iff (n : ℕ) (f : ℕ → Bool) : each n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    change (each n f && f n) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]
theorem someVal_iff (n : ℕ) (f : ℕ → Bool) : someVal n f = true ↔ ∃ i < n, f i = true := by
  have neg (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  rw [someVal,neg,each_iff]
  simp only [neg,not_forall,not_not,exists_prop]
end FlatSign

namespace FlatSign
open Primrec Finset

def L (k m : ℕ) := (m+1)^2 + m^2 * (k*m^2+1)^2
def M (m : ℕ) := (4*m+2)^m
def H (k m : ℕ) := (M m * (4*L k m + 2))^(M m)
def cutoff (k : ℕ) := H k (2^k) ^ (2^k)

def bit (n q i j : ℕ) : ℕ := q / (2^(i*n+j)) % 2
def count (n q i j : ℕ) : ℕ :=
  ∑ a ∈ range n, ∑ b ∈ range n,
    (bit n q i a + bit n q a b + bit n q b j) % 2

def check (k n q : ℕ) : Bool :=
  each n fun i => each n fun j =>
    (bit n q i j == bit n q j i) &&
    (k*(n*n) + 2*(n*n)*bit n q i j == n*n + 2*k*count n q i j)

def classify (k : ℕ) : Bool :=
  !(k == 0) && someVal (cutoff k) fun r =>
    someVal (2^((r+1)*(r+1))) (check k (r+1))

variable {α : Type} [Primcodable α] {n q i j k m : α → ℕ}
lemma bitPR (hn : Primrec n) (hq : Primrec q) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => bit (n x) (q x) (i x) (j x)) :=
  nat_mod.comp (nat_div.comp hq (powerPR.comp (const 2)
    (nat_add.comp (nat_mul.comp hi hn) hj))) (const 2)

lemma countPR (hn : Primrec n) (hq : Primrec q) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => count (n x) (q x) (i x) (j x)) := by
  unfold count
  refine sumPR hn ?_
  refine sumPR (hn.comp fst) ?_
  exact nat_mod.comp (nat_add.comp
    (nat_add.comp
      (bitPR ((hn.comp fst).comp fst) ((hq.comp fst).comp fst) ((hi.comp fst).comp fst) (snd.comp fst))
      (bitPR ((hn.comp fst).comp fst) ((hq.comp fst).comp fst) (snd.comp fst) snd))
    (bitPR ((hn.comp fst).comp fst) ((hq.comp fst).comp fst) snd ((hj.comp fst).comp fst))) (const 2)

lemma checkPR (hk : Primrec k) (hn : Primrec n) (hq : Primrec q) :
    Primrec (fun x => check (k x) (n x) (q x)) := by
  unfold check
  refine allPR hn ?_
  refine allPR (hn.comp fst) ?_
  have a := (hn.comp (@fst α ℕ _ _)).comp (@fst (α × ℕ) ℕ _ _)
  have b := (hq.comp (@fst α ℕ _ _)).comp (@fst (α × ℕ) ℕ _ _)
  have e := (hk.comp (@fst α ℕ _ _)).comp (@fst (α × ℕ) ℕ _ _)
  have r := nat_mul.comp a a
  exact Primrec.and.comp
    (Primrec.beq.comp (bitPR a b (snd.comp fst) snd) (bitPR a b snd (snd.comp fst)))
    (Primrec.beq.comp
      (nat_add.comp (nat_mul.comp e r)
        (nat_mul.comp (nat_mul.comp (const 2) r) (bitPR a b (snd.comp fst) snd)))
      (nat_add.comp r (nat_mul.comp (nat_mul.comp (const 2) e)
        (countPR a b (snd.comp fst) snd))))
lemma LPR (hk : Primrec k) (hm : Primrec m) : Primrec (fun x => L (k x) (m x)) :=
  nat_add.comp (powerPR.comp (nat_add.comp hm (const 1)) (const 2))
    (nat_mul.comp (powerPR.comp hm (const 2))
      (powerPR.comp (nat_add.comp (nat_mul.comp hk (powerPR.comp hm (const 2))) (const 1)) (const 2)))
lemma MPR (hm : Primrec m) : Primrec (fun x => M (m x)) :=
  powerPR.comp (nat_add.comp (nat_mul.comp (const 4) hm) (const 2)) hm
lemma HPR (hk : Primrec k) (hm : Primrec m) : Primrec (fun x => H (k x) (m x)) :=
  powerPR.comp (nat_mul.comp (MPR hm)
    (nat_add.comp (nat_mul.comp (const 4) (LPR hk hm)) (const 2))) (MPR hm)
lemma limitPR : Primrec cutoff :=
  powerPR.comp (HPR .id (powerPR.comp (const 2) .id)) (powerPR.comp (const 2) .id)

theorem classifier : Computable classify := by
  apply Primrec.to_comp
  unfold classify
  refine Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp .id (const 0))) ?_
  refine anyPR limitPR ?_
  have r := nat_add.comp (@snd ℕ ℕ _ _) (const 1)
  refine anyPR (powerPR.comp (const 2) (nat_mul.comp r r)) ?_
  exact checkPR (fst.comp fst) (r.comp fst) snd
end FlatSign

namespace FlatSign
lemma pack (m : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 2) :
    ∃ q < 2^m, ∀ i < m, q / 2^i % 2 = f i := by
  induction m generalizing f with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨q,l,e⟩ := ih (fun i => f (i+1)) (fun i => h _)
    have b := h 0
    refine ⟨2*q + f 0, by rw [pow_succ]; omega, ?_⟩
    rintro (_|i) hi
    · rw [pow_zero,Nat.div_one]; omega
    · rw [pow_succ',← Nat.div_div_eq_div_mul,show (2*q+f 0)/2 = q by omega]
      exact e i (by omega)

lemma packMatrix {n : ℕ} (f : Fin n → Fin n → ℕ) (h : ∀ i j, f i j < 2) :
    ∃ q < 2^(n*n), ∀ i j : Fin n, bit n q i j = f i j := by
  let g := fun t : ℕ => if ht : t/n < n ∧ t%n < n then
      f ⟨t/n,ht.1⟩ ⟨t%n,ht.2⟩ else 0
  obtain ⟨q,l,e⟩ := pack (n*n) g (by intro t; unfold g; split; apply h; decide)
  refine ⟨q,l,?_⟩
  intro i j
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hi : i.val*n+j.val < n*n := calc
    _ < i.val*n+n := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  unfold bit
  rw [e _ hi]
  simp [g,Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt,Nat.mod_eq_of_lt j.isLt,
    mul_comm i.val n]
end FlatSign

namespace FlatSign
open Matrix Finset
variable {k n q : ℕ}
noncomputable def decode (n q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - 2 * (bit n q i j : ℝ)

lemma dich (n q i j : ℕ) : bit n q i j = 0 ∨ bit n q i j = 1 := by
  unfold bit
  omega
lemma signs (n q : ℕ) : nikiforovIsSignMatrix (decode n q) := by
  intro i j
  rcases dich n q i j with h|h <;> norm_num [decode,h]

lemma cube (i j : Fin n) :
    (decode n q * (decode n q * decode n q)) i j =
    (n:ℝ)*n - 2 * count n q i j := by
  have hc : count n q i j = ∑ a : Fin n, ∑ b : Fin n,
      (bit n q i a + bit n q a b + bit n q b j) % 2 := by
    unfold count
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro a _
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hc]
  simp only [Nat.cast_sum, mul_apply,mul_sum]
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, (1 - 2 *
        (((bit n q i a + bit n q a b + bit n q b j) % 2 : ℕ) : ℝ)) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rcases dich n q i a with h|h <;>
        rcases dich n q a b with g|g <;>
          rcases dich n q b j with e|e <;> norm_num [decode,h,g,e]
    _ = _ := by simp [sum_sub_distrib,← mul_sum]

def Cubic (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (k:ℝ) • (A * (A * A)) = ((n:ℝ)*n) • A

theorem checked : check k n q = true ↔ (decode n q).IsSymm ∧ Cubic k (decode n q) := by
  simp only [check,each_iff,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h
    constructor
    · ext i j
      simp [decode,(h i i.isLt j j.isLt).1]
    · ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,cube]
      simp only [decode,of_apply]
      have e := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (h i i.isLt j j.isLt).2
      push_cast at e
      linarith
  · rintro ⟨s,c⟩ i hi j hj
    let a : Fin n := ⟨i,hi⟩
    let b : Fin n := ⟨j,hj⟩
    constructor
    · have e : (1:ℝ) - 2 * bit n q j i = 1 - 2 * bit n q i j := s.apply a b
      exact_mod_cast (show (bit n q i j:ℝ) = bit n q j i by linarith)
    · have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A a b) c
      simp only [Matrix.smul_apply,smul_eq_mul,cube] at e
      simp only [decode,of_apply,a,b] at e
      exact_mod_cast (show (k:ℝ)*(n*n) + 2*(n*n)*bit n q i j =
          n*n + 2*k*count n q i j by linarith)
end FlatSign

namespace FlatSign
theorem encodable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : nikiforovIsSignMatrix A) : ∃ q < 2^(n*n), decode n q = A := by
  classical
  obtain ⟨q,l,e⟩ := packMatrix (fun i j => if A i j = 1 then 0 else 1)
    (by intro i j; split <;> decide)
  refine ⟨q,l,?_⟩
  ext i j
  simp only [decode,Matrix.of_apply,e]
  rcases h i j with t|t <;> norm_num [t]

def Bounded (k : ℕ) : Prop := ∃ n, 0 < n ∧ n ≤ cutoff k ∧
  ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ nikiforovIsSignMatrix A ∧ Cubic k A

theorem classification {k : ℕ} (hk : 0 < k) : classify k = true ↔ Bounded k := by
  simp only [classify,Bool.and_eq_true,someVal_iff,checked]
  constructor
  · rintro ⟨_,r,l,q,_,s,c⟩
    exact ⟨r+1,by omega,l,decode (r+1) q,s,signs _ _,c⟩
  · rintro ⟨_|n,hn,l,A,s,a,c⟩
    · omega
    obtain ⟨q,u,rfl⟩ := encodable a
    exact ⟨by simp [hk.ne'],n,l,q,u,s,c⟩
end FlatSign

namespace FlatSign
open Matrix Finset Unitary
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}

lemma quadratic (h : A.IsHermitian) :
    A * A = t • A ↔ ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = t := by
  have inj : Function.Injective (fun B => conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) B) :=
    (conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)).injective
  rw [← inj.eq_iff,
    map_mul,map_smul,h.conjStarAlgAut_star_eigenvectorUnitary]
  simp only [Function.comp_def,(show ∀ x : ℝ, (RCLike.ofReal x : ℝ) = x from fun _ => rfl),diagonal_mul_diagonal,← diagonal_smul]
  constructor
  · intro e i
    have eq := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) e
    simp only [diagonal_apply_eq,Pi.smul_apply,smul_eq_mul] at eq
    exact (mul_eq_zero.mp (show h.eigenvalues i * (h.eigenvalues i - t) = 0 by linarith)).imp_right sub_eq_zero.mp
  · intro e
    congr 1
    funext i
    rcases e i with g|g <;> simp [g]

lemma trace_rank (h : A.IsHermitian) (e : A * A = t • A) :
    A.trace = (A.rank:ℝ)*t := by
  classical
  rw [h.trace_eq_sum_eigenvalues,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  calc
    _ = ∑ i ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), t := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · exact ((quadratic h).mp e i).resolve_left (by assumption)
      · simp_all
    _ = _ := by simp

lemma gram_trace (a : nikiforovIsSignMatrix A) :
    (Aᴴ * A).trace = (n:ℝ)*n := by
  rw [Matrix.trace]
  calc
    _ = ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [diag_apply,mul_apply]
      apply sum_congr rfl
      intro j _
      rcases a j i with e|e <;> simp [e]
    _ = _ := by simp
end FlatSign

namespace FlatSign
open Matrix
variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
lemma gram_cubic (s : A.IsSymm) (hk : 0 < k) :
    Cubic k A ↔ (Aᴴ*A)*(Aᴴ*A) = ((n:ℝ)*n/k) • (Aᴴ*A) := by
  have kp : (k:ℝ) ≠ 0 := by positivity
  have g := conjTranspose_mul_self_mul_eq_zero A (Aᴴ*A - ((n:ℝ)*n/k) • (1 : Matrix (Fin n) (Fin n) ℝ))
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_one,sub_eq_zero,sub_eq_zero] at g
  rw [g,conjTranspose_eq_transpose_of_trivial,s.eq,div_eq_inv_mul,mul_smul,
    eq_inv_smul_iff₀ kp]
  rfl

lemma spectral_forward (hk : 0 < k) (s : A.IsSymm) (a : nikiforovIsSignMatrix A)
    (r : A.rank = k) {u : ℝ} (_hu : 0 < u)
    (p : ∀ i, let σ := Real.sqrt ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)
              σ = 0 ∨ σ = u) : Cubic k A := by
  have h := posSemidef_conjTranspose_mul_self A
  have e : (Aᴴ*A)*(Aᴴ*A) = (u^2) • (Aᴴ*A) := by
    apply (quadratic h.isHermitian).mpr
    intro i
    have v := Real.sq_sqrt (h.eigenvalues_nonneg i)
    rcases p i with g|g
    · left; rw [g,zero_pow (by decide)] at v; exact v.symm
    · right; rw [g] at v; exact v.symm
  have t := trace_rank h.isHermitian e
  rw [gram_trace a,rank_conjTranspose_mul_self,r] at t
  apply (gram_cubic s hk).mpr
  rw [show (n:ℝ)*n/k = u^2 by
    rw [div_eq_iff (by positivity : (k:ℝ) ≠ 0),mul_comm (u^2)]
    exact t]
  exact e

lemma spectral_backward (hk : 0 < k) (hn : 0 < n) (s : A.IsSymm)
    (a : nikiforovIsSignMatrix A) (c : Cubic k A) : nikiforovInSk k := by
  have h := posSemidef_conjTranspose_mul_self A
  have e := (gram_cubic s hk).mp c
  have hp : 0 < (n:ℝ)*n/k := by positivity
  refine ⟨n,A,s,a,?_,Real.sqrt ((n:ℝ)*n/k),Real.sqrt_pos.mpr hp,?_⟩
  · have t := trace_rank h.isHermitian e
    rw [gram_trace a,rank_conjTranspose_mul_self] at t
    have u : (A.rank:ℝ) = k := by
      apply mul_right_cancel₀ hp.ne'
      rw [← t,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    exact_mod_cast u
  · intro i
    rcases (quadratic h.isHermitian).mp e i with g|g
    · exact Or.inl ((congrArg Real.sqrt g).trans Real.sqrt_zero)
    · exact Or.inr (congrArg Real.sqrt g)

theorem sound (hk : 0 < k) (h : classify k = true) : nikiforovInSk k := by
  obtain ⟨n,hn,_,A,s,a,c⟩ := (classification hk).mp h
  exact spectral_backward hk hn s a c
end FlatSign
