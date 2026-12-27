import FengWangKac.BoltzmannFourierComponents

/-! # The Bobylev differential equation for bounded-energy weak solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

namespace MaxwellWeak

theorem fourier_time (h : MaxwellWeak b m M) (hT : 0 ≤ T) (ξ : Velocity) :
    ContinuousOn (fun s => fourier (m s) ξ) (Icc 0 T) := by
  have hr := h.continuous (cosWave_test ξ).1 hT
  have hi := h.continuous (sinWave_test ξ).1 hT
  refine ((Complex.continuous_ofReal.comp_continuousOn hr).add
    ((Complex.continuous_ofReal.comp_continuousOn hi).mul
      (continuousOn_const (c := Complex.I)))).congr ?_
  intro s hs
  haveI := h.prob s hs.1
  exact (wave_integral ξ).symm

theorem fourier_positive (h : MaxwellWeak b m M) (ξ : Velocity) :
    ContinuousOn (fun s => fourier (m s) ξ) (Ioi (0:ℝ)) := by
  intro t ht
  have hr : 0 < t := ht
  exact ((h.fourier_time (show 0 ≤ t+1 by linarith) ξ).continuousAt
    (Icc_mem_nhds hr (by linarith))).continuousWithinAt

theorem gain_time (h : MaxwellWeak b m M) (hb : b₁.Cutoff) (ξ : Velocity) :
    ContinuousOn (fun t => transformedGain b₁ (fourier (m t)) (fourier (m t)) ξ)
      (Ioi (0:ℝ)) := by
  haveI := angleLaw_prob hb (incoming (ξ,0))
  refine continuousOn_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro t ht
    haveI := h.prob t (le_of_lt ht)
    exact (splitProduct_continuous fourier_continuous fourier_continuous ξ).aestronglyMeasurable
  · intro t ht
    haveI := h.prob t (le_of_lt ht)
    filter_upwards with σ
    rw [splitProduct,norm_mul]
    exact mul_le_one₀ (fourier_norm _) (norm_nonneg _) (fourier_norm _)
  exact ae_of_all _ fun σ => (h.fourier_positive (splitFreq ξ σ).1).mul
    (h.fourier_positive (splitFreq ξ σ).2)

theorem rate_time (h : MaxwellWeak b m M) (hb : b.Folded) (ξ : Velocity) :
    ContinuousOn (fun t => fourierRate b (m t) ξ) (Ioi (0:ℝ)) := by
  have hl : Tendsto (fun ε => 96*M*angleTail b ε*‖ξ‖^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((angleTail_limit hb).const_mul (96*M)).mul_const (‖ξ‖^2)
  have hu : TendstoUniformlyOn (fun ε t => fourierRate (angleCut b ε) (m t) ξ)
      (fun t => fourierRate b (m t) ξ) (𝓝[>] (0:ℝ)) (Ioi (0:ℝ)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun r hr => ?_)
    filter_upwards [hl.eventually (gt_mem_nhds hr)] with ε he t ht
    haveI := h.prob t (le_of_lt ht)
    rw [dist_eq_norm]
    refine (fourierRate_error hb (angleCut_le b ε) (h.energy t (le_of_lt ht)) ξ).trans_lt
      (lt_of_le_of_lt ?_ he)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.bound _ (le_of_lt ht)) (by norm_num))
      (angleTail_nonneg b ε)) (sq_nonneg _)
  refine hu.continuousOn ?_
  filter_upwards [eventually_good_cut hb] with ε he
  refine ((continuousOn_const (c := (angleCut b ε).mass)).smul
    ((h.gain_time he.cutoff ξ).sub (h.fourier_positive ξ))).congr ?_
  intro t ht
  haveI := h.prob t (le_of_lt ht)
  exact fourierRate_cutoff he.cutoff ξ

theorem bobylev (h : MaxwellWeak b m M) (hb : b.Folded) (ht : 0 < t) (ξ : Velocity) :
    HasDerivAt (fun s => fourier (m s) ξ) (fourierRate b (m t) ξ) t := by
  have hh := h.rate_time hb ξ
  have hr : ContinuousOn (fun s => weakRate b (m s) (cosWave ξ)) (Ioi (0:ℝ)) := by
    refine (Complex.continuous_re.comp_continuousOn hh).congr ?_
    intro s _
    simp [fourierRate]
  have hi : ContinuousOn (fun s => weakRate b (m s) (sinWave ξ)) (Ioi (0:ℝ)) := by
    refine (Complex.continuous_im.comp_continuousOn hh).congr ?_
    intro s _
    simp [fourierRate]
  refine (((h.hasDerivAt (cosWave_test ξ).1 hr ht).ofReal_comp.add
    ((h.hasDerivAt (sinWave_test ξ).1 hi ht).ofReal_comp.mul_const Complex.I))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  haveI := h.prob s (le_of_lt hs)
  exact (wave_integral ξ).symm

end MaxwellWeak

end FengWangKac.Boltzmann
