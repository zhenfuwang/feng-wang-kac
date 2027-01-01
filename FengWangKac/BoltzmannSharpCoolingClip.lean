import FengWangKac.BoltzmannSharpCoolingReserve

/-! # A signed comparison using only the bounded collision partners -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

theorem clip_reserve (hM : 0 < M) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hU : 0 ≤ U) (hZ : Z ∈ Icc (0:ℝ) M) (hB : 0 ≤ B)
    (hF : F ≤ Y) (hh : F ≤ 1) (he : 0 < F → W ≤ U ∧ B = Z) :
    W*F ≤ (U/M)*((M-Z)*Y) + (1/M)*(W*B) := by
  have hz := hZ.1
  have hd := sub_nonneg.mpr hZ.2
  by_cases hf : 0 < F
  · obtain ⟨hw,rfl⟩ := he hf
    have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul hw hF hf.le hU) hd
    have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg hW hz)
    field_simp
    linarith only [h₀,h₁]
  exact (mul_nonpos_of_nonneg_of_nonpos hW (le_of_not_gt hf)).trans
    (add_nonneg (by positivity) (by positivity))

theorem compare_reserve (h : Reserve f m R) (hγ : VerySoft γ)
    (hs : FoldAngle s) (ha : s ≤ 2*r) (hf : PositiveDensity f) (hc : Continuous f)
    (hm : ∀ w, f w ≤ f v) :
    m ≤ ((1+R)^3*bracket v^3/f v) * deficit γ f v s +
      (1/f v) * ((tan (s/2)^3)⁻¹ * Morrey.mass v (span R * bracket v * r) f) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  obtain ⟨g,hg,hg',hl,hg₀,hg₁,hg₂,hg₃⟩ := h.portion
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ (1+R)^3 * bracket v^3/f v)
  have hz := (recoil_expected γ v hs (local_measurable hc v (span R * bracket v * r))
    (local_expected hf _ _)).scale (by positivity : 0 ≤ 1/f v)
  obtain ⟨hi',he⟩ := partner_volume γ v hg hg'
  have ht := hh.add hz
  refine (hl.trans_eq he.symm).trans ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  refine clip_reserve hp (Spread.weight_nonneg γ x) (hf.pos _).le (by positivity)
    ⟨(hf.pos _).le,hm _⟩ (local_nonneg hf _ _ _) (hg₁ _) (hg₂ _) ?_
  intro h'
  have hw := hg₃ (partner v x) h'
  exact ⟨clip_weight hγ hR v x hw,indicator_of_mem (recoil_local hs ha hR v x hw) _⟩

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
