import ExtensionJointProjection
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.ContinuousOn

/-! E07-4. Sharp linear endpoint bounds with independently selectable scores
and the Cox score at zero under Breslow handling of tied events. -/
namespace TreeInference.Cohort
open Set Finset
noncomputable section

def contrast {ι} [Fintype ι] (c x : ι→ℝ) := ∑i,c i*x i

def lowerCorner {ι} (A : ι→Set ℝ) (c : ι→ℝ) (i : ι) :=
  if 0≤c i then sInf (A i) else sSup (A i)

def upperCorner {ι} (A : ι→Set ℝ) (c : ι→ℝ) (i : ι) :=
  if 0≤c i then sSup (A i) else sInf (A i)

/-- The marginal sets need not contain their endpoints or even be intervals.
The result uses independent feasibility, i.e. the Cartesian product. -/
theorem sharp_contrast {ι : Type*} [Fintype ι] (A : ι→Set ℝ) (c : ι→ℝ)
    (hn : ∀i,(A i).Nonempty) (hl : ∀i,BddBelow (A i)) (hu : ∀i,BddAbove (A i)) :
    let values := (contrast c) '' Set.pi Set.univ A
    IsGLB values (contrast c (lowerCorner A c)) ∧ IsLUB values (contrast c (upperCorner A c)) := by
  let values := (contrast c) '' Set.pi Set.univ A
  have cont : Continuous (contrast c) := by unfold contrast;fun_prop
  have lowPt : lowerCorner A c ∈ closure (Set.pi Set.univ A) := by
    apply mem_closure_pi.mpr
    intro i _
    unfold lowerCorner
    split
    · exact csInf_mem_closure (hn i) (hl i)
    · exact csSup_mem_closure (hn i) (hu i)
  have highPt : upperCorner A c ∈ closure (Set.pi Set.univ A) := by
    apply mem_closure_pi.mpr
    intro i _
    unfold upperCorner
    split
    · exact csSup_mem_closure (hn i) (hu i)
    · exact csInf_mem_closure (hn i) (hl i)
  have lowVal : contrast c (lowerCorner A c)∈closure values :=
    image_closure_subset_closure_image cont ⟨_,lowPt,rfl⟩
  have highVal : contrast c (upperCorner A c)∈closure values :=
    image_closure_subset_closure_image cont ⟨_,highPt,rfl⟩
  have hb (x : ι→ℝ) (hx : x∈Set.pi Set.univ A) (i : ι) :
      c i*lowerCorner A c i≤c i*x i ∧ c i*x i≤c i*upperCorner A c i := by
    have a := csInf_le (hl i) (hx i (Set.mem_univ i))
    have b := le_csSup (hu i) (hx i (Set.mem_univ i))
    by_cases hc : 0≤c i
    · simp only [lowerCorner,upperCorner,hc,↓reduceIte]
      exact ⟨mul_le_mul_of_nonneg_left a hc,mul_le_mul_of_nonneg_left b hc⟩
    · simp only [lowerCorner,upperCorner,hc,↓reduceIte]
      exact ⟨mul_le_mul_of_nonpos_left b (le_of_not_ge hc),mul_le_mul_of_nonpos_left a (le_of_not_ge hc)⟩
  constructor
  · constructor
    · rintro _ ⟨x,hx,rfl⟩;exact sum_le_sum fun i _ => (hb x hx i).1
    · intro b h
      exact (closure_minimal (show values⊆Ici b from fun _ hx => h hx) isClosed_Ici) lowVal
  · constructor
    · rintro _ ⟨x,hx,rfl⟩;exact sum_le_sum fun i _ => (hb x hx i).2
    · intro b h
      exact (closure_minimal (show values⊆Iic b from fun _ hx => h hx) isClosed_Iic) highVal

def cohortMeanDifference {ι} [DecidableEq ι] (g₁ g₀ : Finset ι) (x : ι→ℝ) :=
  (∑ i∈g₁,x i)/g₁.card-(∑ i∈g₀,x i)/g₀.card

def meanWeights {ι} [DecidableEq ι] (g₁ g₀ : Finset ι) (i : ι) : ℝ :=
  (if i∈g₁ then (1:ℝ)/g₁.card else 0)-(if i∈g₀ then (1:ℝ)/g₀.card else 0)

private theorem indicator_sum {ι} [DecidableEq ι] [Fintype ι] (s : Finset ι) (w : ℝ) (x : ι→ℝ) :
    ∑i,(if i∈s then w else 0)*x i = w*∑i∈s,x i := by
  simp only [ite_mul,zero_mul,←sum_filter,mul_sum,filter_mem_eq_inter,Finset.univ_inter]

theorem mean_as_contrast {ι} [DecidableEq ι] [Fintype ι] (g₁ g₀ : Finset ι) (x : ι→ℝ) :
    cohortMeanDifference g₁ g₀ x=contrast (meanWeights g₁ g₀) x := by
  simp [cohortMeanDifference,contrast,meanWeights,sub_mul,sum_sub_distrib,indicator_sum,div_eq_inv_mul,mul_sum]

def coxAtZero {ι τ} [Fintype τ] (risk events : τ→Finset ι) (x : ι→ℝ) :=
  ∑t,((∑i∈events t,x i)-((events t).card:ℝ)/(risk t).card*∑i∈risk t,x i)

def coxWeights {ι τ} [DecidableEq ι] [Fintype τ] (risk events : τ→Finset ι) (i : ι) : ℝ :=
  ∑t,((if i∈events t then 1 else 0)-
    (if i∈risk t then ((events t).card:ℝ)/(risk t).card else 0))

theorem cox_as_contrast {ι τ} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (risk events : τ→Finset ι) (x : ι→ℝ) :
    coxAtZero risk events x=contrast (coxWeights risk events) x := by
  unfold coxAtZero contrast coxWeights
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i t =>
    ((if i∈events t then (1:ℝ) else 0)-(if i∈risk t then ((events t).card:ℝ)/(risk t).card else 0))*x i)]
  simp only [sub_mul,sum_sub_distrib,indicator_sum,one_mul]

/-- A joint calibration model uses the *same* θ in both ratios. -/
theorem joint_rank {θ} (C : Set θ) (N₁ D₁ N₂ D₂ : θ→ℝ)
    (hD : ∀t∈C,0<D₁ t ∧ 0<D₂ t) :
    (∃t∈C,N₁ t/D₁ t<N₂ t/D₂ t) ↔ ∃t∈C,N₁ t*D₂ t<N₂ t*D₁ t := by
  constructor <;> rintro ⟨t,ht,h⟩ <;> refine ⟨t,ht,?_⟩
  · exact (div_lt_div_iff₀ (hD t ht).1 (hD t ht).2).mp h
  · exact (div_lt_div_iff₀ (hD t ht).1 (hD t ht).2).mpr h

def feasible {α} [LinearOrder α] : α → List (Finset α) → List α → Prop
  | _,[],[] => True
  | t,g::gs,x::xs => x∈g ∧ t<x ∧ feasible x gs xs
  | _,_,_ => False

def greedy {α} [LinearOrder α] : α → List (Finset α) → Option (List α)
  | _,[] => some []
  | t,g::gs =>
    let choices := g.filter (t<·)
    if h : choices.Nonempty then (greedy (choices.min' h) gs).map (List.cons (choices.min' h))
    else none

private theorem earlier {α} [LinearOrder α] (t u : α) (hu : t≤u) (gs : List (Finset α)) (xs : List α)
    (h : feasible u gs xs) : feasible t gs xs := by
  cases gs with
  | nil => cases xs <;> exact h
  | cons g gs =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ⟨h.1,hu.trans_lt h.2.1,h.2.2⟩

/-- Once a rank-pattern grid has been constructed, selecting the smallest
available grid point above the preceding group is sound and complete. -/
theorem greedy_correct {α} [LinearOrder α] (gs : List (Finset α)) (t : α) :
    (∀xs,greedy t gs=some xs → feasible t gs xs) ∧
    ((∃xs,feasible t gs xs) → ∃xs,greedy t gs=some xs) := by
  induction gs generalizing t with
  | nil =>
    constructor
    · intro xs h;have e : ([] : List α)=xs := Option.some.inj h;subst xs;trivial
    · intro _;exact ⟨[],rfl⟩
  | cons g gs ih =>
    let c := g.filter (t<·)
    by_cases h : c.Nonempty
    · let m := c.min' h
      have hm : m∈g ∧ t<m := mem_filter.mp (c.min'_mem h)
      have eq : greedy t (g::gs) = (greedy m gs).map (List.cons m) := by
        simp [greedy,c,h,m]
      rw [eq]
      constructor
      · intro xs he
        cases hg : greedy m gs with
        | none => simp [hg] at he
        | some ys =>
          rw [hg] at he
          obtain rfl := Option.some.inj he
          exact ⟨hm.1,hm.2,(ih m).1 ys hg⟩
      · rintro ⟨xs,hs⟩
        cases xs with
        | nil => exact hs.elim
        | cons x xs =>
          have hh : x∈g ∧ t<x ∧ feasible x gs xs := hs
          have le : m≤x := c.min'_le x (mem_filter.mpr ⟨hh.1,hh.2.1⟩)
          obtain ⟨ys,he⟩ := (ih m).2 ⟨xs,earlier _ _ le _ _ hh.2.2⟩
          exact ⟨m::ys,by simp [he]⟩
    · have eq : greedy t (g::gs)=none := by simpa only [greedy] using (dif_neg h)
      rw [eq]
      constructor
      · intro xs he;contradiction
      · rintro ⟨xs,hs⟩
        cases xs with
        | nil => exact hs.elim
        | cons x xs =>
          exact (h ⟨x,mem_filter.mpr ⟨hs.1,hs.2.1⟩⟩).elim

end
end TreeInference.Cohort
