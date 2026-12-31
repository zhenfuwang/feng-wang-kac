import FengWangKac.BoltzmannHSLReach
import FengWangKac.BoltzmannSpreadExpansion

/-! # Right-angle scattering into an enlarged velocity ball -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


theorem chord_factor (he : 0 < ε) (hd : dot e σ ≤ ε/20) :
    ‖(e:Velocity)+σ‖/2 ≤ 1 ∧ √2 * (‖(e:Velocity)+σ‖/2) ≤ 1+ε/20 := by
  constructor
  · have h := norm_add_le (e:Velocity) (σ:Velocity)
    rw [unit_norm,unit_norm] at h
    linarith
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num),
    div_pow,norm_add_sq_real,unit_norm,unit_norm]
  unfold dot at hd
  linarith [sq_nonneg ε]

theorem out_sub_partner (v w : Velocity) (σ : Direction) :
    (outgoing (v,w) σ).1 - w =
      (speed (v,w)/2) • ((incoming (v,w):Velocity) + σ) := by
  rw [out_eq,smul_add]
  have h : (speed (v,w)/2) • (incoming (v,w):Velocity) = (2:ℝ)⁻¹ • (v-w) := by
    rw [show speed (v,w)/2 = (2:ℝ)⁻¹ * speed (v,w) by ring,
      mul_smul,relative_eq]
    rfl
  rw [h,center]
  dsimp only
  module

theorem first_input (hR : 0 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hv : ‖v-y₀‖ ≤ Spread.outer ε R) (hw : ‖w-y₀‖ ≤ ε/20*R)
    (hd : dot (incoming (v,w)) σ ≤ ε/20) :
    ‖(outgoing (v,w) σ).1 - y₀‖ ≤ R := by
  obtain ⟨hc,hc'⟩ := chord_factor he hd
  refine Spread.input_radius hR he he' hv hw (by positivity) hc hc' ?_
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,out_sub_partner,norm_smul,
    Real.norm_of_nonneg (div_nonneg (speed_nonneg _) (by norm_num))]
  change ‖v-w‖/2 * _ ≤ _ * ‖v-w‖
  exact le_of_eq (by ring)

theorem both_inputs (hR : 0 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hv : ‖v-y₀‖ ≤ Spread.outer ε R) (hw : ‖w-y₀‖ ≤ ε/20*R)
    (hσ : σ ∈ belt (incoming (v,w)) 0 (ε/20)) :
    ‖(outgoing (v,w) σ).1 - y₀‖ ≤ R ∧ ‖(outgoing (v,w) σ).2 - y₀‖ ≤ R := by
  change |dot (incoming (v,w)) σ - 0| ≤ ε/20 at hσ
  rw [sub_zero,abs_le] at hσ
  refine ⟨first_input hR he he' hv hw hσ.2,?_⟩
  have hd : dot (incoming (v,w)) (-σ) ≤ ε/20 := by
    change ⟪_, -(σ:Velocity)⟫_ℝ ≤ _
    rw [inner_neg_right]
    exact neg_le.mp hσ.1
  have h := first_input hR he he' hv hw hd
  have hn : ((-σ : Direction) : Velocity) = -(σ:Velocity) := rfl
  simpa only [outgoing,assemble,hn,smul_neg,← sub_eq_add_neg] using h

theorem speed_lower (hR : 0 ≤ R) (he' : ε ≤ 1/32)
    (hv : R ≤ ‖v-y₀‖) (hw : ‖w-y₀‖ ≤ ε/20*R) :
    R/2 ≤ speed (v,w) := by
  change R/2 ≤ ‖v-w‖
  linarith [norm_sub_le_norm_sub_add_norm_sub v w y₀,
    mul_le_mul_of_nonneg_right he' hR]

theorem outer_antitone (hR : 0 ≤ R) (he : 0 < ε) :
    Spread.outer (2*ε) R ≤ Spread.outer ε R := by
  unfold Spread.outer
  gcongr
  linarith

end HSL
end FengWangKac.Boltzmann
