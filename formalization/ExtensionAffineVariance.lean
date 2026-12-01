import ExtensionAffineCells

/-! E07-5. Exact two-leaf variance with an affine binomial observation
channel, including the stationary point, derived from independent labels. -/
namespace TreeInference.Sampling.AffineVariance
open Finset Filter AffineCells
noncomputable section

def kernel4 (A B C D E y : ℝ) := A*y^4+B*y^3+C*y^2+D*y+E

private theorem shift (A B C D E y t : ℝ) :
    kernel4 A B C D E (y+t)=kernel4 A (B+4*A*t) (C+3*B*t+6*A*t^2)
      (D+2*C*t+3*B*t^2+4*A*t^3) (kernel4 A B C D E t) y := by unfold kernel4;ring

def noise (r : ℝ) := r*(1-r)

theorem central_moments (r : ℝ) (n : ℕ) (A B C D E : ℝ) :
    bernoulli r n (fun x => kernel4 A B C D E (x-n*r))=
      A*(3*(n*noise r)^2+n*noise r*(1-6*noise r))+
      B*(n*noise r*(1-2*r))+C*(n*noise r)+E := by
  induction n generalizing A B C D E with
  | zero => simp [bernoulli,kernel4]
  | succ n ih =>
    rw [bernoulli]
    push_cast
    have T (x : ℝ) : x+1-(n+1)*r=(x-n*r)+(1-r) := by ring
    have F (x : ℝ) : x-(n+1)*r=(x-n*r)+(-r) := by ring
    simp only [T,F,shift A B C D E _ (1-r),shift A B C D E _ (-r)]
    rw [ih,ih]
    unfold noise kernel4
    ring

/-- The quadratic component orthogonal to the centered count. -/
def second (r n y : ℝ) := y^2-(1-2*r)*y-n*noise r

theorem orthogonal_second_moment (r : ℝ) (n : ℕ) (A B : ℝ) :
    bernoulli r n (fun x => (A*(x-n*r)+B*second r n (x-n*r))^2)=
      A^2*n*noise r+2*B^2*n*(n-1)*(noise r)^2 := by
  let t := A-B*(1-2*r)
  let c := -B*n*noise r
  have id (y : ℝ) : (A*y+B*second r n y)^2=
      kernel4 (B^2) (2*B*t) (t^2+2*B*c) (2*t*c) (c^2) y := by
    dsimp [second,kernel4,t,c];ring
  simp only [id,central_moments]
  dsimp [t,c,noise];ring

/-- For r=a+bu and v=r(1-r), the two variance components are
16(1-2u)^2 v/(nb^2) and 32v^2/[n(n-1)b^4]. -/
theorem corrected_variance (u a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 1<n) :
    let r := a+b*u
    draws univ (probability r) n (fun z => (corrected a b n (z.count true)-4*u*(1-u))^2)=
      16*(1-2*u)^2*noise r/(n*b^2)+32*(noise r)^2/((n:ℝ)*(n-1)*b^4) := by
  let r := a+b*u
  let A := 4*(1-2*u)/((n:ℝ)*b)
  let B := -4/((n:ℝ)*(n-1)*b^2)
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have nz : (n:ℝ)≠0 := by linarith
  have no : (n:ℝ)-1≠0 := by linarith
  have id (x : ℝ) : corrected a b n x-4*u*(1-u)=A*(x-n*r)+B*second r n (x-n*r) := by
    dsimp [corrected,A,B,second,r,noise]
    field_simp [hb,nz,no]
    ring
  change draws univ (probability r) n (fun z => (corrected a b n (z.count true)-4*u*(1-u))^2)=_
  rw [count_law r n (fun x => (corrected a b n x-4*u*(1-u))^2)]
  simp only [id,orthogonal_second_moment]
  dsimp only [A,B]
  field_simp [hb,nz,no]
  ring

def plugin (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  4*((x/n-a)/b)*(1-(x/n-a)/b)

def pluginMean (u a b : ℝ) (n : ℕ) :=
  4*u*(1-u)-4*noise (a+b*u)/(n*b^2)

theorem plugin_expectation (u a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 0<n) :
    draws univ (probability (a+b*u)) n (fun z => plugin a b n (z.count true))=pluginMean u a b n := by
  have id (x : ℝ) : plugin a b n x=(-4/b^2)*(x/n)^2+(4/b+8*a/b^2)*(x/n)+(-4*a/b-4*a^2/b^2) := by
    unfold plugin;field_simp [hb];ring
  rw [count_law _ _ (plugin a b n)]
  rw [show plugin a b n=(fun x => (-4/b^2)*(x/n)^2+(4/b+8*a/b^2)*(x/n)+(-4*a/b-4*a^2/b^2)) from funext id,
    quadratic_frequency _ _ hn]
  dsimp [pluginMean,noise]
  have nz : (n:ℝ)≠0 := by positivity
  field_simp [hb,nz];ring

def slope (u b : ℝ) := 4*(1-2*u)/b
def curvature (b : ℝ) := -4/b^2

/-- The first component uses the centering at the actual expectation of the
plugin score, including its affine-channel bias. -/
theorem plugin_variance (u a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 0<n) :
    let r := a+b*u
    let v := noise r
    draws univ (probability r) n (fun z => (plugin a b n (z.count true)-pluginMean u a b n)^2)=
      (slope u b/n+curvature b*(1-2*r)/(n:ℝ)^2)^2*n*v+
      2*(curvature b/(n:ℝ)^2)^2*n*(n-1)*v^2 := by
  let r := a+b*u
  let A := slope u b/n+curvature b*(1-2*r)/(n:ℝ)^2
  let B := curvature b/(n:ℝ)^2
  have nz : (n:ℝ)≠0 := by positivity
  have id (x : ℝ) : plugin a b n x-pluginMean u a b n=A*(x-n*r)+B*second r n (x-n*r) := by
    dsimp [plugin,pluginMean,A,B,slope,curvature,second,r,noise]
    field_simp [hb,nz]
    ring
  change draws univ (probability r) n (fun z => (plugin a b n (z.count true)-pluginMean u a b n)^2)=_
  rw [count_law r n (fun x => (plugin a b n x-pluginMean u a b n)^2)]
  simp only [id,orthogonal_second_moment]
  rfl

/-- The plugin estimator has the stated n-scaled asymptotic variance.
At u=1/2 its leading (first-order) contribution is exactly zero. -/
theorem plugin_variance_limit (u a b : ℝ) (hb : b≠0) :
    let r := a+b*u
    Tendsto (fun n : ℕ => (n:ℝ)*draws univ (probability r) n
      (fun z => (plugin a b n (z.count true)-pluginMean u a b n)^2)) atTop
      (nhds ((slope u b)^2*noise r)) := by
  let r := a+b*u
  let f (t : ℝ) := (slope u b+curvature b*(1-2*r)*t)^2*noise r+
    2*(curvature b)^2*t*(1-t)*(noise r)^2
  have c : Continuous f := by dsimp [f];fun_prop
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := (c.tendsto 0).comp inv
  have val : f 0=(slope u b)^2*noise r := by simp [f]
  rw [val] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nz : (n:ℝ)≠0 := by positivity
  change f ((n:ℝ)⁻¹)=(n:ℝ)*draws _ _ _ _
  rw [plugin_variance u a b hb n hn]
  dsimp [f,r]
  field_simp [nz]
  ring

theorem corrected_variance_limit (u a b : ℝ) (hb : b≠0) :
    let r := a+b*u
    Tendsto (fun n : ℕ => (n:ℝ)*draws univ (probability r) n
      (fun z => (corrected a b n (z.count true)-4*u*(1-u))^2)) atTop
      (nhds ((slope u b)^2*noise r)) := by
  let r := a+b*u
  let f (t : ℝ) := (slope u b)^2*noise r+(32*(noise r)^2/b^4)*t/(1-t)
  have c : ContinuousAt f 0 := by dsimp [f];fun_prop (disch := norm_num)
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := c.tendsto.comp inv
  have val : f 0=(slope u b)^2*noise r := by simp [f]
  rw [val] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hnr : (1:ℝ)<n := by exact_mod_cast hn
  have nz : (n:ℝ)≠0 := by linarith
  have no : (n:ℝ)-1≠0 := by linarith
  change f ((n:ℝ)⁻¹)=(n:ℝ)*draws _ _ _ _
  rw [corrected_variance u a b hb n hn]
  dsimp only [f,r,slope]
  rw [show 1-((n:ℝ)⁻¹)=((n:ℝ)-1)/n by field_simp]
  field_simp [hb,nz,no]
  ring

theorem balanced_cells (n : ℕ) (hn : 1<n) :
    draws univ (probability (1/2)) n (fun z => (corrected 0 1 n (z.count true)-1)^2)=
      2/((n:ℝ)*(n-1)) := by
  have h := corrected_variance (1/2) 0 1 (by norm_num) n hn
  norm_num [noise] at h
  exact h

open TreeInference.Addressed

theorem tree_variance (i j : Address) (hc : ¬ (i <+: j ∨ j <+: i))
    (p : Address→ℝ) (hs : p i+p j=1) (l : Address→ℝ) (hl : ∀e,e≠[]→0<l e)
    (a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 1<n) :
    let r := a+b*p i
    draws univ (probability r) n (fun z => (corrected a b n (z.count true)-score {i,j} l hl p)^2)=
      16*(1-2*p i)^2*noise r/(n*b^2)+32*(noise r)^2/((n:ℝ)*(n-1)*b^4) := by
  rw [two_leaf_score i j hc p hs l hl,show p j=1-p i by linarith]
  exact corrected_variance _ _ _ hb _ hn

end
end TreeInference.Sampling.AffineVariance
