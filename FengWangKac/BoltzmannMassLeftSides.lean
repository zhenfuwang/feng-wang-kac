import FengWangKac.BoltzmannMassLeftFew

/-! # Regularity at both endpoints from the same sequence of mean costs -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem transfer (h : CapMass.Growth f a K m) (he : f =ᵐ[volume] g) :
    CapMass.Growth g a K m := by
  intro r hr h₀ hu
  have he' : LocalMass.sample (CapMass.cap r) g = LocalMass.sample (CapMass.cap r) f := by
    funext w
    apply integral_congr_ae
    filter_upwards [he] with v hv
    simp only [hv]
  rw [CapMass.peak,he']
  exact h r hr h₀ hu

theorem Few.final_time (h : Few u (-γ-2) b₁ s T)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (ht : s < T) (hb' : b₁ < 1) :
    LocallyBounded u T := by
  obtain ⟨P₂,hq⟩ := MassTime.choose S.soft hb.exponent.1 rfl
    (by linarith : ν₀ < -γ-2) (by linarith : (1+b₁)/2 < 1)
  have ht' := hs.trans_lt ht
  obtain ⟨E,hE,h₀⟩ := from_prefixes hl hb hc ht'
    (by linarith only [P₂.gain,MassTime.index P₂] : -(γ+ν₀) < 2+P₂.p)
  obtain ⟨M,hM,P,hp,hB,hp'⟩ := h.stages hE
  obtain ⟨K,hK,hg⟩ := Left.iterate (version_limit hl) (fun _ hy => version_density hl hy)
    hb P₂ hs ht hM (by linarith only [hq] : b₁ < 2*P₂.q-1) hp
    (fun i => (hB i).imp_right fun h => h.version hl hs)
  apply h₀ P hp' K hK
  intro n
  exact transfer (hg n T ⟨ht'.le,le_rfl⟩
    (by rw [sub_self]; exact (span_pos P₂ (radius_pos _)).le)) (version_eq hl ht'.le)

theorem Few.initial_time (h : Few u (-γ-2) b₁ s T)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (hb' : b₁ < 1) :
    LocallyBounded u s := by
  obtain ⟨P₂,hq⟩ := MassTime.choose S.soft hb.exponent.1 rfl
    (by linarith : ν₀ < -γ-2) hb'
  obtain ⟨E,hE,h₀⟩ := from_prefixes hl hb hc hs
    (by linarith only [P₂.gain,MassTime.index P₂] : -(γ+ν₀) < 2+P₂.p)
  obtain ⟨M,hM,P,hp,hB,hp'⟩ := h.stages hE
  obtain ⟨K,hK,hg⟩ := MassTime.iterate (version_limit hl) (fun _ hy => version_density hl hy)
    hb P₂ hs.le ht hM hq hp (fun i => (hB i).imp_right fun h => h.version hl hs.le)
  apply h₀ P hp' K hK
  intro n
  exact transfer (hg n s ⟨le_rfl,le_add_of_nonneg_right (span_pos P₂ (radius_pos _)).le⟩)
    (version_eq hl hs.le)

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
