import FengWangKac.BoltzmannTransversePeakSlots

/-! # Lower angular weights and selection on disjoint parts of the grazing band -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def portion (l r ν₀ : ℝ) (n : ℕ) := l*(2*r)^(-1-ν₀)*(r/n/2)

theorem portion_eq (hr : 0 < r) (hn : 0 < (n:ℝ)) (l ν₀ : ℝ) :
    portion l r ν₀ n * n = bandCost l 1 ν₀ * r^(-ν₀) / 2 := by
  rw [portion,bandCost,show -1-ν₀ = -ν₀-1 by ring,
    Real.rpow_sub (show 0 < 2*r by positivity),Real.rpow_one,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,mul_one]
  field_simp

theorem slot_measure (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < r) (he : 2*r ≤ π/2)
    (i : Fin n) :
    angleMeasure b (slot r i) ≠ ⊤ ∧ portion l r ν₀ n ≤ (angleMeasure b).real (slot r i) := by
  have hn := count i
  have hm : MeasurableSet (slot r i) := measurableSet_Ioc
  have ht := ne_top_of_le_ne_top (band_measure hb hr he).1
    (measure_mono (show slot r i ⊆ band r from fun _ h => inside hr h))
  have he' : slot r i ⊆ Ioc 0 (π/2) := fun _ hs => folded hr he hs
  have hl : ENNReal.ofReal (l*(2*r)^(-1-ν₀)) * volume (slot r i) ≤ angleMeasure b (slot r i) := by
    rw [← Packets.rays_marginal b pole hm,Packets.rays_power hb pole hm he',← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm] with s hs
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (he' hs).1 (inside hr hs).2
        (by linarith [hb.exponent.1] : -1-ν₀ ≤ 0)) hb.lower_pos.le).trans (hb.lower s (he' hs)))
  have hx := ENNReal.toReal_mono ht hl
  have hp := hb.lower_pos
  rw [slot,Real.volume_Ioc,add_sub_cancel_left,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hx
  exact ⟨ht,hx⟩

theorem pick (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < r) (he : 2*r ≤ π/2)
    (hu : Integrable u₃ (angleMeasure b)) (hp : ∀ s, FoldAngle s → 0 ≤ u₃ s) (i : Fin n) :
    ∃ t ∈ slot r i, portion l r ν₀ n * u₃ t ≤ ∫ s in slot r i, u₃ s ∂angleMeasure b := by
  obtain ⟨ht,hl⟩ := slot_measure hb hr he i
  have hh := hb.lower_pos
  have hn := count i
  have h : 0 < (angleMeasure b).real (slot r i) :=
    lt_of_lt_of_le (by unfold portion; positivity : 0 < portion l r ν₀ n) hl
  have h₀ : angleMeasure b (slot r i) ≠ 0 := by
    intro hz
    simp [measureReal_def,hz] at h
  obtain ⟨t,h₁,h₂⟩ := exists_le_setAverage h₀ ht hu.integrableOn
  refine ⟨t,h₁,(mul_le_mul hl h₂ (hp t (folded hr he h₁)) h.le).trans_eq ?_⟩
  rw [setAverage_eq,smul_eq_mul,mul_inv_cancel_left₀ h.ne']

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
