import FengWangKac.BoltzmannLateTime

/-! # Transferring relaxation to the particle entropy with independent Gaussian constants -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

def relaxationFactor (c C a A d M l L D : ℝ) :=
  lateFactor (min (min c a) (min d l)) (max (max C A) (max M L)) D

theorem ExponentialRelaxation.factor_one (hr : ExponentialRelaxation u g d M l L D δ)
    (h : TwoGaussians f c C a A) : 1 ≤ relaxationFactor c C a A d M l L D := by
  have hd := hr.bounds.lower_pos
  have hl := hr.bounds.decay
  have hc := h.lower_pos
  have ha := h.decay
  have hC := h.upper_pos
  exact lateFactor_one (by positivity) (by positivity) D

theorem LocalSolution.relaxation (hX : LocalSolution W (u 0) C a X)
    (hu : GaussianCurve u T c C a A) (hr : ExponentialRelaxation u g d M l L D δ)
    (hw : LocalFrequency W B) (hn : 2 ≤ n) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let P := relaxationFactor c C a A d M l L D
    normalizedEntropy (X t) (tensorDensity (u t)) ≤
      P * normalizedEntropy (X s) (tensorDensity (u s)) + P * exp (-(δ/2)*s) := by
  let l₀ := min (min c a) (min d l)
  let L₀ := max (max C A) (max M L)
  have h₀ := left_mem_Icc.mpr hu.time
  have hi := hu.bounds 0 h₀
  have hl : 0 < l₀ := lt_min (lt_min hi.lower_pos hi.decay)
    (lt_min hr.bounds.lower_pos hr.bounds.decay)
  have hL : 0 < L₀ := hi.upper_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : GaussianProfile l₀ L₀ (u r) :=
    (hu.bounds r hr).profile (hu.density r hr) (by unfold l₀; exact min_le_of_left_le (min_le_left _ _))
      (by unfold l₀; exact min_le_of_left_le (min_le_right _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have hg : GaussianProfile l₀ L₀ g := hr.bounds.profile hr.density
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have h₂ : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  have hf (r : ℝ) (h : r ∈ Icc 0 T) := (hX.law r h.1).entropy_pair (hu.density r h) (hu.bounds r h)
  exact late_time_comparison hl hL hr.amplitude hr.rate (by omega : 0 < n) hst
    (hp s h₁) (hp t h₂) hg (hr.distance s hs) (hr.distance t h₂.1) (hf s h₁) (hf t h₂)
    (fun h₃ h₄ => hX.contraction hi.decay hw hn (hu.density 0 h₀) hi hr.equilibrium hr.density
      hr.measurable hr.bounds hs hst h₃.integrable h₄.integrable)

end FengWangKac.Boltzmann
