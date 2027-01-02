import FengWangKac.BoltzmannTransversePeakBudget

/-! # Lower bound on the average angular deficit for any selection of sample angles -/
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

theorem integrated (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j 0) (hr : 0 < r) (ha : 0 < a)
    (hW : X^3 * Morrey.mass x (region M X r) f ≤ threshold M B j * f x*r^3) :
    (∫ w, g w * sectionValue f x (region M X r) a w) ≤ area M * r^2 * a * (f x/8) := by
  have hX := hg.size
  have hM := hg.radius
  have hR : 0 < region M X r := by unfold region; positivity
  let s := amplitude M B j * r / (X^3*a)
  have hs : 0 < s := by have := amplitude_pos hM hg.bound hg.power; unfold s; positivity
  have hx := hf.pos x
  have hu : ∀ z, window f x (region M X r) z ≤ f x := by
    intro z
    unfold window localPart
    by_cases h : x+z ∈ closedBall x (region M X r)
    · rw [indicator_of_mem h]; exact hm _
    rw [indicator_of_notMem h]; exact hx.le
  have hi := hg.toDistribution.young ha hR (by positivity) (window_expected hf hc _ _)
    (window_meas hc _ _) (fun z => local_nonneg hf _ _ _) hu hs
  exact (mul_le_mul_iff_right₀ (show 0 < 2*s by positivity)).mp
    (hi.trans (budget hX hM hg.bound hg.power hr ha hx hW rfl))

theorem mean (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j 0) (hγ : VerySoft γ) (hr : 0 < r) (he : 2*r ≤ π/2)
    (hW : X^3 * Morrey.mass x (region M X r) f ≤ threshold M B j * f x*r^3)
    (hn : 0 < (n:ℝ)) (hθ : ∀ i, θ i ∈ slot r i)
    (hw : Resolves f x (region M X r) (mesh M r n)) :
    n * (f x/4/(M*X)^3) ≤ ∑ i, deficit γ f x (θ i) := by
  have hM := hg.radius
  have ha : 0 < mesh M r n := by unfold mesh; positivity
  have hi := (grid_sum hf hc hm hg hγ hr he hθ hw).trans (integrated hf hc hm hg hr ha hW)
  rw [area_eq hM _ hn,mul_assoc (unitVol * _)] at hi
  have h₀ := (mul_le_mul_iff_right₀ (mul_pos unitVol_pos (pow_pos ha 3))).mp hi
  rw [Fintype.sum_prod_type] at h₀
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib] at h₀
  have hx := mul_pos hn (hf.pos x)
  have hp := hg.size
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h₀,mul_pos hn hx]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
