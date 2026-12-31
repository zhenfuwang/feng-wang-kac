import FengWangKac.BoltzmannHSEcfFlow
import FengWangKac.BoltzmannHSEkArc

/-! # Unweighted spin marginals for each of the three moving velocities -/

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

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem volume_spoke (s : ℝ) :
    MeasurePreserving (fun J => spoke J s) (spinLaw 0) volume := by
  have he : powerLaw 0 = volume := by simp [powerLaw]
  exact he ▸ spinLaw_preserving 0 s

theorem partner_value (hf : Expected volume f B) (hm : Measurable f) (v : Velocity) :
    Expected (spinLaw 0) (fun J => f (partner v J)) B := by
  have hp : MeasurePreserving (partner v) (spinLaw 0) volume :=
    (volume.measurePreserving_sub_left v).comp (volume_spoke 0)
  exact ⟨hp.integrable_comp_of_integrable hf.integrable,
    (integral_preserving hp hm.aestronglyMeasurable).trans_le hf.le⟩

theorem transfer (hc : 0 < c) (hf : Expected volume f B) (hm : Measurable f)
    (v : Velocity) (s : ℝ) :
    Expected (spinLaw 0) (fun J => f (v-c • spoke J s)) ((c^3)⁻¹*B) := by
  obtain ⟨V,hV,_⟩ := frame_circle s
  have hp := spin_dilate hc 0 V
  rw [sub_zero,Real.rpow_neg hc.le,Real.rpow_ofNat] at hp
  have hi := partner_value hf hm v
  have hme : Measurable (fun J => f (partner v J)) :=
    hm.comp (continuous_partner continuous_const continuous_id).measurable
  have he := integral_preserving hp hme.aestronglyMeasurable
  have hi' := hp.integrable_comp_of_integrable
    (hi.integrable.smul_measure ENNReal.ofReal_ne_top)
  simp only [Function.comp_def,partner,spoke,frame_mul,hV,smul_smul,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (c^3)⁻¹)] at he hi' ⊢
  refine ⟨hi',he.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)

abbrev jolt (v : Velocity) (s : ℝ) (J : Spin) := v+Boltzmann.kick s J
abbrev mate (v : Velocity) (s : ℝ) (J : Spin) := partner v J-Boltzmann.kick s J

theorem mate_value (hs : FoldAngle s) (hf : Expected volume f B) (hm : Measurable f)
    (hB : 0 ≤ B) (v : Velocity) :
    Expected (spinLaw 0) (fun J => f (mate v s J)) (8*B) := by
  have hc := hs.half_pos
  simp only [mate,partner_half]
  refine (transfer hs.half_pos hf hm v (s/2)).trans
    (mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ (by positivity)).mpr ?_) hB)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs.half_lower 3]

theorem sin_pos (hs : FoldAngle s) : 0 < sin (s/2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2,Real.pi_pos])

theorem jolt_value (hs : FoldAngle s) (hf : Expected volume f B) (hm : Measurable f)
    (v : Velocity) :
    Expected (spinLaw 0) (fun J => f (jolt v s J)) ((sin (s/2)^3)⁻¹*B) := by
  let g := fun w : Velocity => f (v-w)
  have hp := volume.measurePreserving_sub_left v
  have hg : Expected volume g B := ⟨hp.integrable_comp_of_integrable hf.integrable,
    (integral_preserving hp hm.aestronglyMeasurable).trans_le hf.le⟩
  have he := transfer (sin_pos hs) hg (hm.comp hp.measurable) 0 (s/2+π/2)
  simpa only [g,jolt,kick_half,zero_sub,sub_neg_eq_add] using he

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
