import FengWangKac.BoltzmannHSEapDamping

/-! # Velocity integration against the translated radial cone -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

def blur (r t : ℝ) (y z : Velocity) := bump ‖z‖ * cone r (y+t • z)

theorem blur_int (hr : 0 < r) (y : Velocity) (t : ℝ) :
    Integrable (blur r t y) := by
  have hm : Measurable (blur r t y) :=
    (bump_cont.measurable.comp measurable_norm).mul
      ((probe_cone hr).cont.measurable.comp (measurable_const.add
        (measurable_const.smul measurable_id)))
  refine ring_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [blur,Real.norm_of_nonneg (mul_nonneg (bump_mem _).1 (cone_mem hr _).1)]
  exact mul_le_of_le_one_right (bump_mem _).1 (cone_mem hr _).2

theorem blur_nn (hr : 0 < r) (t : ℝ) (y z : Velocity) :
    0 ≤ blur r t y z := mul_nonneg (bump_mem _).1 (cone_mem hr _).1

theorem scaled_center (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (h : ‖y+t • z‖ ≤ r) : z ∈ closedBall (t⁻¹ • (-y)) (4/K) := by
  have hK' := zero_lt_one.trans_le hK
  have ht' : 0 < t := by nlinarith
  rw [mem_closedBall,dist_eq_norm,show z-t⁻¹ • (-y) = t⁻¹ • (y+t • z) by
    rw [smul_add,inv_smul_smul₀ ht'.ne',smul_neg]; abel,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht'.le)).trans
    (by rw [inv_mul_eq_div,div_le_div_iff₀ ht' hK']; linarith)

theorem blur_inside (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (y : Velocity) (hz : z ∉ closedBall (t⁻¹ • (-y)) (4/K)) :
    cone r (y+t • z) = 0 := cone_zero hr (le_of_not_ge fun h => hz (scaled_center hr hK ht h))

theorem blur_zero (hr : 0 < r) (ht : t ∈ Icc (K*r/4) (K*r)) (hK : 1 ≤ K)
    (hy : 3*K*r ≤ ‖y‖) (z : Velocity) : blur r t y z = 0 := by
  have hK' := zero_lt_one.trans_le hK
  have ht' : 0 < t := (by positivity : 0 < K*r/4).trans_le ht.1
  unfold blur
  by_cases hz : bump ‖z‖ = 0
  · rw [hz,zero_mul]
  have hi := norm_sub_norm_le y (-(t • z))
  rw [norm_neg,norm_smul,Real.norm_of_nonneg ht'.le,sub_neg_eq_add] at hi
  have hh : r ≤ ‖y+t • z‖ := by
    linarith [ht.2,mul_le_mul_of_nonneg_left (bump_pos hz).2.le ht'.le,
      le_mul_of_one_le_left hr.le hK]
  rw [cone_zero hr hh,mul_zero]

def blurCost := (π*4/3)*4^3

theorem blurCost_pos : 0 < blurCost := by unfold blurCost; positivity

theorem blur_volume (hK : 1 ≤ K) (y : Velocity) :
    volume.real (closedBall y (4/K)) = blurCost / K^3 := by
  rw [volume_velocity_ball _ (by positivity),blurCost]
  ring

theorem blur_mass (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t) (y : Velocity) :
    (∫ z, blur r t y z) ≤ blurCost / K^3 := by
  let E := closedBall (t⁻¹ • (-y)) (4/K)
  have hi : IntegrableOn (fun _ => (1:ℝ)) E := integrableOn_const measure_closedBall_lt_top.ne
  refine (integral_mono (blur_int hr y t) (hi.integrable_indicator measurableSet_closedBall)
    (fun z => ?_)).trans_eq ?_
  · by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact mul_le_one₀ (bump_mem _).2 (cone_mem hr _).1 (cone_mem hr _).2
    rw [indicator_of_notMem hz,blur,blur_inside hr hK ht y hz,mul_zero]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one]
  exact blur_volume hK _

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
