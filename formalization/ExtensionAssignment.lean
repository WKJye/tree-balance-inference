import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! Exact random assignment of a fixed collection of abundances to labelled
positions, including coincident depths and repeated abundances. -/
namespace TreeInference.Assignment
open Finset Equiv

/-- Multiplicity of each class in the remaining labelled positions. -/
def profile {n q : ℕ} (d : Fin n → Fin q) (a : Fin q) : ℕ :=
  ∑ i, if d i=a then 1 else 0

def removeSlot {q} (c : Fin q → ℕ) (a b : Fin q) := c b - (if a=b then 1 else 0)

/-- Test-function form of the histogram. An indicator selects one atom or a
tail, while the constant one selects the total multiplicity. -/
def histogram {q : ℕ} (depth : Fin q → ℚ) :
    (n : ℕ) → (Fin n → ℚ) → (Fin q → ℕ) → (ℚ → ℕ) → ℕ
  | 0, _, _, test => test 0
  | n+1, w, c, test => ∑ a, c a * histogram depth n (fun i => w i.succ) (removeSlot c a)
                               (fun b => test (w 0*depth a + b))

theorem histogram_active {n q} (h : Fin q → ℚ) (w : Fin (n+1) → ℚ)
    (c : Fin q → ℕ) (f : ℚ → ℕ) :
    histogram h (n+1) w c f =
      ∑ a ∈ univ.filter (fun a => 0<c a), c a *
        histogram h n (fun i => w i.succ) (removeSlot c a) (fun b => f (w 0*h a+b)) := by
  rw [histogram, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases he : 0<c a
  · simp [he]
  · simp [Nat.eq_zero_of_not_pos he]

private def afterChoice {n q} (d : Fin (n+1) → Fin q) (j : Fin (n+1)) (i : Fin n) :=
  d (swap 0 j i.succ)

private theorem profile_after {n q} (d : Fin (n+1) → Fin q) (j : Fin (n+1)) :
    profile (afterChoice d j) = removeSlot (profile d) (d j) := by
  funext a
  unfold removeSlot profile
  have he := Equiv.sum_comp (swap 0 j) (fun i => if d i=a then (1:ℕ) else 0)
  rw [Fin.sum_univ_succ] at he
  simp only [swap_apply_left] at he
  change _ = _ - _
  rw [← he,Nat.add_sub_cancel_left]
  rfl

private theorem group_slots {n q} (d : Fin n → Fin q) (f : Fin q → ℕ) :
    (∑ a, profile d a*f a) = ∑ i, f (d i) := by
  simp only [profile,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

/-- Pointwise equality between the dynamic program and the full symmetric
group. This holds for every rational weight tuple, every (possibly repeated)
depth class and every statistic of the dot product. -/
theorem histogram_exact {q} (depth : Fin q → ℚ) (n : ℕ) (w : Fin n → ℚ)
    (d : Fin n → Fin q) (test : ℚ → ℕ) :
    histogram depth n w (profile d) test =
      ∑ σ : Perm (Fin n), test (∑ i, w i * depth (d (σ i))) := by
  induction n generalizing test with
  | zero => simp [histogram,Fintype.card_perm]
  | succ n ih =>
    let tail := fun i : Fin n => w i.succ
    let residual := fun (a : Fin q) (b : ℚ) => test (w 0*depth a+b)
    change (∑ a,profile d a*histogram depth n tail (removeSlot (profile d) a) (residual a)) = _
    rw [group_slots]
    have hterm (j : Fin (n+1)) :
        histogram depth n tail (removeSlot (profile d) (d j)) (residual (d j)) =
        ∑ τ : Perm (Fin n), test (∑ i,w i*depth (d (Perm.decomposeFin.symm (j,τ) i))) := by
      rw [←profile_after d j,ih]
      apply sum_congr rfl
      intro τ _
      rw [Fin.sum_univ_succ]
      simp [residual,tail,afterChoice]
    simp_rw [hterm]
    let f := fun (σ : Perm (Fin (n+1))) => test (∑ i, w i*depth (d (σ i)))
    exact (Fintype.sum_prod_type (fun x => f (Perm.decomposeFin.symm x))).symm.trans
      (Equiv.sum_comp Perm.decomposeFin.symm f)

theorem histogram_total {q} (depth : Fin q → ℚ) (n : ℕ) (w : Fin n → ℚ) (d : Fin n → Fin q) :
    histogram depth n w (profile d) (fun _ => 1) = n.factorial := by
  simp [histogram_exact,Fintype.card_perm]

/-- Product sample space for two independently permuted strata. Repeated
application gives the convolution for any finite list of strata. -/
theorem histogram_convolution {q r n m} (h : Fin q → ℚ) (k : Fin r → ℚ)
    (w : Fin n → ℚ) (v : Fin m → ℚ) (d : Fin n → Fin q) (e : Fin m → Fin r)
    (test : ℚ → ℕ) :
    histogram h n w (profile d) (fun b => histogram k m v (profile e) (fun c => test (b+c))) =
      ∑ στ : Perm (Fin n) × Perm (Fin m),
        test ((∑ i, w i*h (d (στ.1 i))) + ∑ j, v j*k (e (στ.2 j))) := by
  simp only [histogram_exact,Fintype.sum_prod_type]

/-- Rational input to the histogram solver for a single exchangeability stratum. -/
structure Table where
  size : ℕ
  classes : ℕ
  weights : Fin size → ℚ
  depth : Fin classes → ℚ
  slot : Fin size → Fin classes

def tableHistogram : List Table → (ℚ → ℕ) → ℕ
  | [], test => test 0
  | s::ss, test => histogram s.depth s.size s.weights (profile s.slot)
      (fun b => tableHistogram ss (fun c => test (b+c)))

/-- Actual labelled assignments in all strata, including the unique empty assignment. -/
def Assignments : List Table → Type
  | [] => Unit
  | s::ss => Perm (Fin s.size) × Assignments ss

instance tableAssignmentsFinite (ss : List Table) : Fintype (Assignments ss) := by
  induction ss with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons s ss ih => exact instFintypeProd _ _

def assignmentTotal : (ss : List Table) → Assignments ss → ℚ
  | [], _ => 0
  | s::ss, (σ,τ) => (∑ i, s.weights i*s.depth (s.slot (σ i))) + assignmentTotal ss τ

theorem tableHistogram_exact (ss : List Table) (test : ℚ → ℕ) :
    tableHistogram ss test = ∑ σ : Assignments ss, test (assignmentTotal ss σ) := by
  induction ss generalizing test with
  | nil => change test 0 = ∑ _ : Unit,test 0; simp
  | cons s ss ih =>
    rw [tableHistogram,histogram_exact]
    simp_rw [ih]
    exact (Fintype.sum_prod_type (fun στ : Perm (Fin s.size) × Assignments ss =>
      test (assignmentTotal (s::ss) στ))).symm

theorem tableHistogram_constant (ss : List Table) (c : ℕ) :
    tableHistogram ss (fun _ => c) = (ss.map (fun s => s.size.factorial)).prod*c := by
  induction ss with
  | nil => simp [tableHistogram]
  | cons s ss ih =>
    simp only [tableHistogram,ih,histogram_exact,sum_const,card_univ,Fintype.card_perm,
      Fintype.card_fin,smul_eq_mul,List.map_cons,List.prod_cons,mul_assoc]

/-- Exact atom probability after convolution, with the labelled denominator. -/
def atomProbability (ss : List Table) (b : ℚ) : ℚ :=
  (tableHistogram ss (fun x => if x=b then 1 else 0) : ℚ)/(ss.map (fun s => s.size.factorial)).prod

theorem atomProbability_exact (ss : List Table) (b : ℚ) :
    atomProbability ss b = ((∑ σ : Assignments ss, if assignmentTotal ss σ=b then 1 else 0 : ℕ) : ℚ) /
      Fintype.card (Assignments ss) := by
  have hc := tableHistogram_constant ss 1
  simp only [tableHistogram_exact,sum_const,card_univ,smul_eq_mul,mul_one] at hc
  simp only [atomProbability,tableHistogram_exact,hc]

noncomputable section

/-- Uniform expectation over a finite set of labels, retaining repetitions of observed values. -/
def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

private theorem average_const {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) :
    average (fun _ : α => a) = a := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average,hc]

private theorem average_scale {α : Type*} [Fintype α] (a : ℝ) (f : α→ℝ) :
    average (fun i => a*f i) = a*average f := by simp only [average,←mul_sum];ring

private theorem average_sum {α β : Type*} [Fintype α] [Fintype β] (f : β → α → ℝ) :
    average (fun i => ∑ j, f j i) = ∑ j, average (f j) := by
  simp only [average, ←sum_div]
  rw [sum_comm]

private theorem perm_right {α : Type*} [Fintype α] [DecidableEq α] (τ : Perm α) (f : Perm α → ℝ) :
    average (fun σ => f (σ*τ)) = average f := by
  unfold average
  rw [show (∑ σ, f (σ*τ)) = ∑ σ, f σ from Equiv.sum_comp (Equiv.mulRight τ) f]

theorem assigned_mean {α : Type*} [Fintype α] [DecidableEq α] (w : α→ℝ) (i : α) :
    average (fun σ : Perm α => w (σ i)) = average w := by
  have he (j : α) : average (fun σ : Perm α => w (σ j)) = average (fun σ : Perm α => w (σ i)) := by
    have h := perm_right (swap i j) (fun σ => w (σ i))
    simpa only [Perm.mul_apply,swap_apply_left] using h
  have h := average_sum (fun (j : α) (σ : Perm α) => w (σ j))
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Equiv.sum_comp,average_const] at h
  haveI : Nonempty α := ⟨i⟩
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  change _ / _ = _ / _
  change average (fun σ : Perm α => w (σ i)) = (∑ j,w j)/Fintype.card α
  exact (eq_div_iff hc).mpr (by linarith only [h])

def dot {α : Type*} [Fintype α] (w d : α → ℝ) (σ : Perm α) := ∑ i, d i*w (σ i)

theorem dot_mean {α : Type*} [Fintype α] [DecidableEq α] (w d : α → ℝ) :
    average (dot w d) = (Fintype.card α : ℝ)*average w*average d := by
  change average (fun σ : Perm α => ∑ i,d i*w (σ i)) = _
  simp only [average_sum,average_scale,assigned_mean,←sum_mul]
  by_cases hc : Fintype.card α=0
  · simp [average,hc]
  · have hc' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold average
    field_simp [hc']
    ring

private theorem centered_total {α : Type*} [Fintype α] (w : α → ℝ) :
    ∑ i, (w i-average w) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  by_cases hc : Fintype.card α=0
  · haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp hc
    simp [hc]
  · have hc' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold average
    field_simp [hc']

private theorem cov_row {α : Type*} [Fintype α] [DecidableEq α]
    (x : α→ℝ) (hx : ∑ i, x i=0) (i j : α) (hij : j ≠ i) :
    average (fun σ : Perm α => x (σ i)*x (σ j)) =
      -average (fun a => x a ^ 2)/((Fintype.card α : ℝ)-1) := by
  let c := average (fun σ : Perm α => x (σ i)*x (σ j))
  let a := average (fun k => x k ^ 2)
  have he (k : α) (hk : k ≠ i) : average (fun σ : Perm α => x (σ i)*x (σ k)) = c := by
    have h := perm_right (swap j k) (fun σ => x (σ i)*x (σ j))
    simpa only [Perm.mul_apply, swap_apply_left,swap_apply_of_ne_of_ne hij.symm hk.symm] using h
  have hd : average (fun σ : Perm α => x (σ i)*x (σ i)) = a := by
    change _ = average (fun k => x k^2)
    rw [show (fun k => x k^2) = (fun k => x k*x k) by funext k;ring]
    exact assigned_mean (fun k => x k*x k) i
  have hf (k : α) : average (fun σ : Perm α => x (σ i)*x (σ k)) = c+(if k=i then a-c else 0) := by
    by_cases hk : k=i
    · subst k; simp [hd]
    · simp [he k hk,hk]
  have h := average_sum (fun (k : α) (σ : Perm α) => x (σ i)*x (σ k))
  simp only [←mul_sum,Equiv.sum_comp,hx,mul_zero,average_const,hf,sum_add_distrib,
    sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul] at h
  have hn : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨j,i,hij⟩
  have hn' : (1:ℝ)<Fintype.card α := by exact_mod_cast hn
  change c = -a / _
  apply (eq_div_iff (by linarith : (Fintype.card α:ℝ)-1 ≠ 0)).mpr
  linarith only [h]

private theorem centered_dot_second {α : Type*} [Fintype α] [DecidableEq α]
    (x y : α → ℝ) (hx : ∑ i, x i=0) (hy : ∑ i, y i=0) (hn : 1 < Fintype.card α) :
    average (fun σ : Perm α => (dot x y σ)^2) =
      (∑ i,x i^2)*(∑ i,y i^2)/((Fintype.card α : ℝ)-1) := by
  let a := average (fun k => x k^2)
  let b := -a/((Fintype.card α:ℝ)-1)
  have he (i j : α) : average (fun σ : Perm α => x (σ i)*x (σ j)) =
      b+(if j=i then a-b else 0) := by
    by_cases h : j=i
    · subst j
      simp only [↓reduceIte,add_sub_cancel]
      change _ = average (fun k => x k^2)
      rw [show (fun k => x k^2) = (fun k => x k*x k) by funext k;ring]
      exact assigned_mean (fun k => x k*x k) i
    · simp only [h,↓reduceIte,add_zero]
      exact cov_row x hx _ _ h
  have hterm (σ : Perm α) : (dot x y σ)^2 =
      ∑ i, ∑ j, (y i*y j)*(x (σ i)*x (σ j)) := by
    simp only [dot,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hrow (i : α) : (∑ j, (y i*y j)*(b+if j=i then a-b else 0)) = (a-b)*y i^2 := by
    simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
      ←sum_mul,←mul_sum,hy,mul_zero,zero_mul,zero_add]
    ring
  simp only [hterm,average_sum,average_scale,he,hrow,←mul_sum]
  have hn' : (1:ℝ)<Fintype.card α := by exact_mod_cast hn
  dsimp [a,b,average]
  field_simp [show (Fintype.card α:ℝ) ≠ 0 by linarith,show (Fintype.card α:ℝ)-1 ≠ 0 by linarith]
  ring

/-- Exact permutation variance with both margins centered within the stratum. -/
theorem dot_variance {α : Type*} [Fintype α] [DecidableEq α] (w d : α → ℝ)
    (hn : 1 < Fintype.card α) :
    average (fun σ : Perm α => (dot w d σ - average (dot w d))^2) =
      (∑ i,(w i-average w)^2)*(∑ i,(d i-average d)^2)/((Fintype.card α : ℝ)-1) := by
  let x := fun i => w i-average w
  let y := fun i => d i-average d
  have hcenter (σ : Perm α) : dot w d σ - average (dot w d) = dot x y σ := by
    rw [dot_mean]
    simp only [dot,x,y,sub_mul,mul_sub,sum_sub_distrib,←mul_sum,←sum_mul,
      Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul]
    have hn' : (0:ℝ)<Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
    unfold average
    field_simp [hn'.ne']
    ring
  simp only [hcenter]
  exact centered_dot_second x y (centered_total w) (centered_total d) hn

private def preservingEquiv {α β : Type*} (w : α→β) :
    {σ : Perm α // ∀ i, w (σ i)=w i} ≃ ((b : β) → Perm {i // w i=b}) where
  toFun σ b := σ.1.subtypePerm (fun i => by rw [σ.2 i])
  invFun τ := ⟨ofFiberEquiv τ,ofFiberEquiv_map τ⟩
  left_inv σ := by apply Subtype.ext;ext i;rfl
  right_inv τ := by
    funext b
    ext ⟨i,hi⟩
    cases hi
    rfl

private def placementEquiv {α β : Type*} (w : α→β) (τ : Perm α) :
    {σ : Perm α // ∀ i, w (σ i)=w (τ i)} ≃ {σ : Perm α // ∀ i, w (σ i)=w i} where
  toFun σ := ⟨σ.1*τ⁻¹,fun i => by simpa [Perm.mul_apply] using σ.2 (τ⁻¹ i)⟩
  invFun σ := ⟨σ.1*τ,fun i => σ.2 (τ i)⟩
  left_inv σ := by apply Subtype.ext;simp
  right_inv σ := by apply Subtype.ext;simp

/-- Each distinct abundance assignment has exactly the same number of labelled
permutations, the product of the factorials of its multiplicities. -/
theorem repeated_assignment_multiplicity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (w : α → β) (τ : Perm α) :
    Fintype.card {σ : Perm α // ∀ i, w (σ i)=w (τ i)} =
      ∏ b : β, (Fintype.card {i // w i=b}).factorial := by
  rw [Fintype.card_congr ((placementEquiv w τ).trans (preservingEquiv w)),Fintype.card_pi]
  simp only [Fintype.card_perm]

private theorem average_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    average (fun i => f i+g i) = average f+average g := by
  simp [average,sum_add_distrib,add_div]

private theorem average_centered_shift {α : Type*} [Fintype α] [Nonempty α] (f : α→ℝ) (c : ℝ) :
    average (fun i => (f i-c)^2) =
      average (fun i => (f i-average f)^2)+(average f-c)^2 := by
  have he (i : α) : (f i-c)^2 = (f i-average f)^2+
      (2*(average f-c)*f i+(c^2-(average f)^2)) := by ring
  simp only [he,average_add,average_scale,average_const]
  ring

structure Stratum where
  size : ℕ
  weights : Fin size → ℝ
  depths : Fin size → ℝ

def Stratum.mean (s : Stratum) := s.size * average s.weights * average s.depths

def Stratum.variance (s : Stratum) :=
  if 1<s.size then
    (∑ i,(s.weights i-average s.weights)^2)*(∑ i,(s.depths i-average s.depths)^2)/((s.size:ℝ)-1)
  else 0

private theorem stratum_mean (s : Stratum) : average (dot s.weights s.depths) = s.mean := by
  simpa [Stratum.mean] using dot_mean s.weights s.depths

private theorem stratum_variance (s : Stratum) :
    average (fun σ => (dot s.weights s.depths σ-s.mean)^2) = s.variance := by
  by_cases h : 1<s.size
  · simp only [←stratum_mean,Stratum.variance,h,↓reduceIte]
    simpa only [Fintype.card_fin] using dot_variance s.weights s.depths (by simpa only [Fintype.card_fin] using h)
  · have he : Subsingleton (Fin s.size) := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      simpa only [Fintype.card_fin] using Nat.le_of_not_gt h
    haveI := he
    have ht (σ : Perm (Fin s.size)) : dot s.weights s.depths σ = s.mean := by
      rw [←stratum_mean]
      let f := dot s.weights s.depths
      have hc : f = fun _ => f σ := by funext τ;rw [Subsingleton.elim τ σ]
      exact (show f σ = average f by conv_rhs => rw [hc,average_const])
    simp [ht,Stratum.variance,h,average_const]

/-- Nested finite averages take one independent uniform permutation in each stratum. -/
def strataLaw : List Stratum → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | s::ss, f => average (fun σ => strataLaw ss (fun b => f (dot s.weights s.depths σ+b)))

private theorem strata_shifted_mean (ss : List Stratum) (c : ℝ) :
    strataLaw ss (fun b => c+b) = c+(ss.map Stratum.mean).sum := by
  induction ss generalizing c with
  | nil => simp [strataLaw]
  | cons s ss ih =>
    change average (fun σ => strataLaw ss (fun b => c+(dot s.weights s.depths σ+b))) = _
    simp only [←add_assoc,ih,average_add,average_const,stratum_mean,List.map_cons,List.sum_cons]

theorem strata_mean (ss : List Stratum) : strataLaw ss id = (ss.map Stratum.mean).sum := by
  simpa using strata_shifted_mean ss 0

private theorem strata_squared_shift (ss : List Stratum) (c : ℝ) :
    strataLaw ss (fun b => (b-c)^2) =
      ((ss.map Stratum.mean).sum-c)^2+(ss.map Stratum.variance).sum := by
  induction ss generalizing c with
  | nil => simp [strataLaw]
  | cons s ss ih =>
    have he (a b : ℝ) : (a+b-c)^2 = (b-(c-a))^2 := by ring
    have hs (a : ℝ) : ((ss.map Stratum.mean).sum-(c-a))^2 =
        (a-(c-(ss.map Stratum.mean).sum))^2 := by ring
    simp only [strataLaw,he,ih,hs, average_add,average_const,List.map_cons,List.sum_cons]
    rw [average_centered_shift (dot s.weights s.depths) (c-(ss.map Stratum.mean).sum),
      stratum_mean, stratum_variance]
    ring

/-- Conditional variance is the sum of the per-stratum contributions; strata
of size zero or one contribute zero. -/
theorem strata_variance (ss : List Stratum) :
    strataLaw ss (fun b => (b-strataLaw ss id)^2) = (ss.map Stratum.variance).sum := by
  simp only [strata_mean,strata_squared_shift,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]

end
end TreeInference.Assignment
