import FengWangKac.BoltzmannEntropyCompactRoot

/-! # Translation compactness using only a peak, a fourth moment and entropy production -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem reduce (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hm : Measurable f)
    (hn : Measurable g) (h₁ : Expected volume (fun v => √(f v)) B)
    (h₂ : Expected volume (fun v => √(g v)) B) (hd : 0 < δ)
    (h : Expected volume (fun v => (f v-g v)^2) ε) :
    Expected volume (fun v => |f v-g v|) (δ*(B+B)+(δ^2)⁻¹*ε) :=
  (((h₁.add h₂).scale hd.le).add (h.scale (by positivity : 0 ≤ (δ^2)⁻¹))).mono
    (hm.sub hn).abs (fun _ => abs_nonneg _) (fun v => split_root (hf v) (hg v) hd)

theorem tolerance (B : ℝ) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ ⦃f g : Velocity → ℝ⦄, (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) →
      Measurable f → Measurable g → Expected volume (fun v => √(f v)) B →
      Expected volume (fun v => √(g v)) B → Expected volume (fun v => (f v-g v)^2) η →
      Expected volume (fun v => |f v-g v|) ε := by
  obtain ⟨δ,hd,hd'⟩ := choose_length (B+B) (half_pos hε)
  obtain ⟨η,he,he'⟩ := choose_length ((δ^2)⁻¹) (half_pos hε)
  refine ⟨η,he,?_⟩
  intro f g hf hg hm hn h₁ h₂ h
  exact (reduce hf hg hm hn h₁ h₂ hd h).trans (by linarith only [hd',he'])

theorem translation (hb : PowerAngles b β ν₀ (π/2) l D) (J K : ℝ)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄, LogSlice f c C a A L →
      VerySoft γ → (∀ v, f v ≤ M) → moment 4 f ≤ J → dissipationRate b γ f ≤ K →
      ∀ z : Velocity, ‖z‖ ≤ r → Expected volume (fun v => |f (v-z)-f v|) ε := by
  obtain ⟨η,he,h⟩ := tolerance (rootPrice J) hε
  obtain ⟨r,hr,h'⟩ := square hb J J K hM he
  refine ⟨r,hr,?_⟩
  intro f γ c C a A L hf hγ hu hj hk z hz
  have ha := root hf hj
  have hm := hf.continuous.measurable
  refine h (fun _ => (hf.density.pos _).le) (fun _ => (hf.density.pos _).le)
    (hm.comp (measurable_id.sub measurable_const)) hm ?_ ha
    (h' hf hγ hu (moment_le hf (by decide) (by decide) hj)
      (moment_le hf (by decide) (by decide) hj) hk z hz)
  exact ⟨ha.integrable.comp_sub_right z,(integral_sub_right_eq_self _ z).le.trans ha.le⟩

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
