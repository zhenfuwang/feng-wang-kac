import FengWangKac.BoltzmannSpreadVolume

/-! # Uniform volume bounds for both postcollisional maps at large angles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem scaled_input (γ s : ℝ) (hf : Measurable f) (hi : Integrable f)
    (hp : ∀ z, 0 ≤ f z) (hc : 1/2 ≤ c) :
    Expected (spinLaw γ) (fun x => weight γ x * f (c • spoke x s)) (8 * ∫ z, f z) := by
  have hc' : 0 < c := by linarith
  obtain ⟨hx,he⟩ := compensate γ s (hf.comp (measurable_const.smul measurable_id))
    (hi.comp_smul hc'.ne')
  refine ⟨hx,he.trans_le ?_⟩
  change (∫ z, f (c • z)) ≤ _
  rw [Measure.integral_comp_smul_of_nonneg volume f c (hR := hc'.le),smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hp)
  simp only [Velocity,finrank_euclideanSpace_fin]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hc 3]

theorem half_sin_lower (hs : FoldAngle s) (hl : π/3 ≤ s) : 1/2 ≤ sin (s/2) := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [hs.2,pi_pos]) (by linarith)

theorem post_input (γ : ℝ) (v : Velocity) (hs : FoldAngle s) (hl : π/3 ≤ s)
    (hf : Measurable f) (hi : Integrable f) (hp : ∀ z, 0 ≤ f z) :
    Expected (spinLaw γ) (fun x => weight γ x * f (v + kick s x)) (8 * ∫ z, f z) ∧
    Expected (spinLaw γ) (fun x => weight γ x * f (partner v x - kick s x)) (8 * ∫ z, f z) := by
  constructor
  · have he := scaled_input (f := fun z => f (v+z)) γ (s/2+π/2)
      (hf.comp (measurable_const.add measurable_id))
      (((measurePreserving_add_left volume v).integrable_comp hf.aestronglyMeasurable).mpr hi) (fun _ => hp _) (half_sin_lower hs hl)
    rw [integral_add_left_eq_self] at he
    simpa only [kick_half] using he
  have he := scaled_input (f := fun z => f (v-z)) γ (s/2)
    (hf.comp (measurable_const.sub measurable_id))
    ((integrable_comp_sub_left _ v).mpr hi) (fun _ => hp _) hs.half_lower
  rw [integral_sub_left_eq_self] at he
  simpa only [partner_half] using he

end Spread

end FengWangKac.Boltzmann
