import ExtensionTreeKernel

/-! Adding one previously unseen clone of prescribed mass to a finite set of
labelled nodes. The identities use the actual ordered three-draw kernel. -/
namespace TreeInference.HiddenAtom
open Finset
noncomputable section

def measure {α} [DecidableEq α] (q : α→ℝ) (z : α) (e : ℝ) (i : α) :=
  if i=z then e else (1-e)*q i

def mean {α} (s : Finset α) (q : α→ℝ) (f : α→ℝ) := ∑ i∈s, q i*f i

private theorem mean_add {α} (s : Finset α) (p f g : α→ℝ) :
    mean s p (fun x => f x+g x)=mean s p f+mean s p g := by simp [mean,mul_add,sum_add_distrib]

private theorem mean_scale {α} (s : Finset α) (p f : α→ℝ) (c : ℝ) :
    mean s p (fun x => c*f x)=c*mean s p f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem mean_insert {α} [DecidableEq α] (s : Finset α) (p : α→ℝ) (z : α) (hz : z∉s)
    (e : ℝ) (f : α→ℝ) :
    mean (insert z s) (measure p z e) f=e*f z+(1-e)*mean s p f := by
  simp only [mean,sum_insert hz,measure,↓reduceIte,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h : i≠z := fun h => hz (h ▸ hi)
  simp only [h,↓reduceIte];ring

theorem triple_mean {α} (s : Finset α) (p : α→ℝ) (f : α→α→α→ℝ) :
    tripleMean s p f=mean s p (fun i => mean s p (fun j => mean s p (f i j))) := by
  rw [Addressed.tripleMean_as_sums]
  simp only [mean,mul_sum,mul_assoc]

def oneHit {α} (s : Finset α) (p : α→ℝ) (z : α) (f : α→α→α→ℝ) :=
  mean s p (fun j => mean s p (f z j))+
  mean s p (fun i => mean s p (f i z))+
  mean s p (fun i => mean s p (fun j => f i j z))

def twoHits {α} (s : Finset α) (p : α→ℝ) (z : α) (f : α→α→α→ℝ) :=
  mean s p (f z z)+mean s p (fun i => f z i z)+mean s p (fun i => f i z z)

/-- Partition the ordered triples by the exact set of coordinates equal to the new leaf. -/
theorem triple_insert {α} [DecidableEq α] (s : Finset α) (p : α→ℝ) (z : α) (hz : z∉s)
    (e : ℝ) (f : α→α→α→ℝ) :
    tripleMean (insert z s) (measure p z e) f =
      (1-e)^3*tripleMean s p f + e*(1-e)^2*oneHit s p z f +
        e^2*(1-e)*twoHits s p z f + e^3*f z z z := by
  simp only [triple_mean,mean_insert s p z hz,mean_scale,mean_add,oneHit,twoHits]
  ring

private theorem ker_self {α} (m : MetricSpace α) (i j : α) : kernelAt m i i j=0 := by
  letI := m
  simp [kernelAt,referenceDistance]

private theorem ker_end {α} (m : MetricSpace α) (i j : α) (hi : i≠j) :
    kernelAt m i j i=1 ∧ kernelAt m i j j=1 := by
  letI := m
  have hd : 0<dist i j := dist_pos.mpr hi
  simp only [kernelAt,referenceDistance,dist_self,dist_comm j i,add_zero]
  constructor <;> field_simp <;> ring

private theorem zero_mean {α} (s : Finset α) (p : α→ℝ) :
    mean s p (fun _=>0)=0 := by simp [mean]

private theorem mean_congr {α} (s : Finset α) (p f g : α→ℝ) (h : ∀i∈s, f i=g i) :
    mean s p f=mean s p g := sum_congr rfl (fun i hi => by rw [h i hi])

/-- Ordered-pair form of the manuscript's single-hidden-node numerator.
The double-hit term uses the mean of the two orientations and simplifies to
one branch balance when the branch score is symmetric. -/
theorem numerator_insert {α} [DecidableEq α] (s : Finset α) (q : α→ℝ) (z : α) (hz : z∉s)
    (e : ℝ) (m : MetricSpace α) (β : α→α→ℝ) :
    let f := fun i j k => kernelAt m i j k*β i j
    tripleMean (insert z s) (measure q z e) f =
      (1-e)^3*tripleMean s q f + e*(1-e)^2*oneHit s q z f +
        e^2*(1-e)*mean s q (fun i => β z i+β i z) := by
  dsimp only
  rw [triple_insert s q z hz]
  simp only [ker_self,zero_mul,mul_zero,add_zero,twoHits,zero_mean,zero_add,mean_add]
  have hh₁ : mean s q (fun i => kernelAt m z i z*β z i) = mean s q (fun i=>β z i) := by
    apply mean_congr;intro i hi
    rw [(ker_end m z i (fun he => hz (he ▸ hi))).1,one_mul]
  have hh₂ : mean s q (fun i => kernelAt m i z z*β i z) = mean s q (fun i=>β i z) := by
    apply mean_congr;intro i hi
    rw [(ker_end m i z (fun he => hz (he ▸ hi))).2,one_mul]
  rw [hh₁,hh₂]

theorem denominator_insert {α} [DecidableEq α] (s : Finset α) (q : α→ℝ) (z : α) (hz : z∉s)
    (e : ℝ) :
    (1-∑i∈insert z s,(measure q z e i)^3)/3 =
      (1-e)^3*((1-∑i∈s,(q i)^3)/3)+e*(1-e) := by
  have he (i) (hi : i∈s) : measure q z e i=(1-e)*q i := by
    simp [measure,show i≠z from fun h => hz (h ▸ hi)]
  rw [sum_insert hz, show measure q z e z=e by simp [measure]]
  simp only [sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x^3) (he i hi)),mul_pow,←mul_sum]
  ring

theorem finite_denominator {α} (s : Finset α) (m : MetricSpace α) (q : α→ℝ)
    (hq : ∑i∈s,q i=1) :
    tripleMean s q (kernelAt m)/2=(1-∑i∈s,(q i)^3)/3 := by
  classical
  letI := m
  let p := fun i : s => q i
  have hp : ∑ i,p i=1 := (sum_coe_sort s q).trans hq
  have hw := reference_denominator p hp
  have hR (i j k : s) : referenceDistance i j k=kernelAt m i.val j.val k.val := rfl
  have expand (f : α→α→α→ℝ) : (∑ i : s, ∑ j : s, ∑ k : s,f i j k) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
    simp_rw [fun i j : s => sum_coe_sort s (f i j)]
    simp_rw [fun i : s => sum_coe_sort s (fun j => ∑ k∈s, f i j k)]
    exact sum_coe_sort s (fun i => ∑ j∈s,∑ k∈s, f i j k)
  simp only [p,hR] at hw
  rw [expand (fun i j k => q i*q j*q k*kernelAt m i j k),sum_coe_sort s (fun i=>q i^3)] at hw
  simpa only [Addressed.tripleMean_as_sums] using hw

theorem normalized_insert {α} [DecidableEq α] (s : Finset α) (q : α→ℝ) (z : α) (hz : z∉s)
    (e : ℝ) (hq : ∑i∈s,q i=1) : ∑i∈insert z s,measure q z e i=1 := by
  have hh := mean_insert s q z hz e (fun _=>1)
  simpa only [mean,mul_one,hq,add_sub_cancel] using hh

/-- Geometric numerator and denominator obtained from the filled tree. The
unseen endpoint may attach anywhere on the rooted skeleton. -/
theorem score_insert (s : Finset Addressed.Address) (q : Addressed.Address→ℝ) (z : Addressed.Address)
    (hz : z∉s) (e : ℝ) (length : Addressed.Address→ℝ) (hl : ∀ a, a≠[] → 0<length a)
    (hq : ∑ i∈s,q i=1) :
    let m := Addressed.metric length hl
    let p := measure q z e
    let β := fun i j => branchPairBalance p (Addressed.branches (insert z s) i j)
    let f := fun i j k => kernelAt m i j k*β i j
    Addressed.score (insert z s) length hl p =
      ((1-e)^3*(tripleMean s q f/2)+e*(1-e)^2*(oneHit s q z f/2)+
        e^2*(1-e)*(mean s q (fun i=>β z i+β i z)/2))/
      ((1-e)^3*((1-∑i∈s,(q i)^3)/3)+e*(1-e)) := by
  dsimp only
  unfold Addressed.score stableScore
  let m := Addressed.metric length hl
  let p := measure q z e
  let β := fun i j => branchPairBalance p (Addressed.branches (insert z s) i j)
  let f := fun i j k => kernelAt m i j k*β i j
  change tripleMean (insert z s) p f / tripleMean (insert z s) p (kernelAt m) = _
  have hN := numerator_insert s q z hz e m β
  have hW := (finite_denominator (insert z s) m p (normalized_insert s q z hz e hq)).trans
    (denominator_insert s q z hz e)
  rw [←hW]
  change _ = _ / (tripleMean (insert z s) p (kernelAt m)/2)
  rw [show tripleMean (insert z s) p f / tripleMean (insert z s) p (kernelAt m) =
       (tripleMean (insert z s) p f/2) / (tripleMean (insert z s) p (kernelAt m)/2) by ring]
  rw [hN]
  congr 1
  ring

private theorem attached_mass (s : Finset Addressed.Address) (q : Addressed.Address→ℝ)
    (z a : Addressed.Address) (hz : z∉s) (e : ℝ) :
    branchMass (Addressed.descendants (insert z s) a) (measure q z e)=
      (1-e)*branchMass (Addressed.descendants s a) q+e*(if a <+: z then 1 else 0) := by
  simp only [Addressed.descendants,branchMass,sum_filter]
  have he := mean_insert s q z hz e (fun i => if a <+: i then 1 else 0)
  simpa only [mean,mul_ite,mul_one,mul_zero,add_comm] using he

theorem local_derivative (a b A B : ℝ) (h : 0<a+b) :
    HasDerivAt (fun e => splitBalance ((1-e)*a+e*A) ((1-e)*b+e*B))
      (4*(b-a)*(b*A-a*B)/(a+b)^3) 0 := by
  have ha : HasDerivAt (fun e : ℝ => (1-e)*a+e*A) (-a+A) 0 := by
    convert (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id _)).mul_const a).add
      ((hasDerivAt_id (0:ℝ)).mul_const A) using 1; simp
  have hb : HasDerivAt (fun e : ℝ => (1-e)*b+e*B) (-b+B) 0 := by
    convert (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id _)).mul_const b).add
      ((hasDerivAt_id (0:ℝ)).mul_const B) using 1; simp
  have hh := (((ha.const_mul 4).mul hb).div ((ha.add hb).pow 2) (by simpa using pow_ne_zero 2 h.ne'))
  convert hh using 1
  simp only [sub_zero,one_mul,zero_mul,add_zero]
  field_simp [h.ne']
  ring

/-- Derivative of an existing, diverging pair's branch balance directly
from its actual address subtrees upon inserting one new mass. -/
theorem branch_derivative (s : Finset Addressed.Address) (q : Addressed.Address→ℝ)
    (z i j a b : Addressed.Address) (hz : z∉s) (hi : i∈s) (hj : j∈s)
    (hs : Addressed.splitPaths i j=some (a,b))
    (h : 0<branchMass (Addressed.descendants s a) q+branchMass (Addressed.descendants s b) q) :
    let x := branchMass (Addressed.descendants s a) q
    let y := branchMass (Addressed.descendants s b) q
    let A : ℝ := if a <+: z then 1 else 0
    let B : ℝ := if b <+: z then 1 else 0
    HasDerivAt (fun e => branchPairBalance (measure q z e) (Addressed.branches (insert z s) i j))
       (4*(y-x)*(y*A-x*B)/(x+y)^3) 0 := by
  dsimp only
  simp only [Addressed.branches,mem_insert_of_mem hi,mem_insert_of_mem hj,and_self,
    ↓reduceIte,hs,Option.map_some,branchPairBalance,attached_mass s q z _ hz]
  change HasDerivAt (fun e => splitBalance (branchMass (Addressed.descendants (insert z s) a) (measure q z e))
    (branchMass (Addressed.descendants (insert z s) b) (measure q z e))) _ 0
  simp only [attached_mass s q z _ hz]
  exact local_derivative _ _ _ _ h

end
end TreeInference.HiddenAtom
