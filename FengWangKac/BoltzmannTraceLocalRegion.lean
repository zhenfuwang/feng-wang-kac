import FengWangKac.BoltzmannTraceLocalSteps

/-! # Simultaneous control of an expanding region and its distant boundary -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

variable {w₀ : Indices γ₁ ν₀}

structure Region (f : Velocity → ℝ) (w : Indices γ₁ ν₀) (κ μ θ ρ : ℝ) : Prop where
  steps : ∀ y, bracket y ≤ ρ^(-θ) →
    RadiusStep f y w.n κ (ρ^(-μ)) (ρ^w.m) (ρ^(-w.q)) (ρ^(-1:ℝ)) (ρ^(w.q+3))
  boundary : ∀ y, bracket y = ρ^(-θ) → ∀ r ∈ Ioc (0:ℝ) 1, Budget f r κ (ρ^(-μ)) →
      sample (CapMass.cap r) f y ≤ ρ^w.m*r^κ

theorem region (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T) (h : Margin w₀ κ μ θ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Region (u T) w₀ κ μ θ ρ := by
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hk' : 0 < κ := by linarith
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν'
  obtain ⟨c₀,hc,hF⟩ := CapMass.positive_ball hl hb
  obtain ⟨H,h₀⟩ := tilt w₀.n
  obtain ⟨C,hs⟩ := slope_exists w₀.n
  let P := 2*(1+8*(48:ℝ)^w₀.n)
  have hp : 0 < P := by unfold P; positivity
  have hf := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) hp.le ν₀
  obtain ⟨d,hd,hd'⟩ := duration hf
  let δ := min d T
  have hδ : 0 < δ := lt_min hd ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,base hl hk' h.growth w₀.m (w₀.q+3),
    h.tune hc hb.lower_pos hδ hp (CapMass.nearCost γ G) H C G] with ρ hr hbase hw
  have hr' := hr.1
  have hu : 1 ≤ ρ^(-μ) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_nonpos.mpr h.positive.le))
  have hv : 2*(1+8*48^w₀.n*ρ^(-μ)) ≤ P*ρ^(-μ) := by
    unfold P
    linarith only [hu]
  have hP : ρ^(-μ) ≤ P*ρ^(-μ) :=
    le_mul_of_one_le_left (by positivity) (by unfold P; linarith [show 0 ≤ (48:ℝ)^w₀.n by positivity])
  have h₁ : ∀ y, bracket y ≤ ρ^(-θ) → RadiusStep (u T) y w₀.n κ (ρ^(-μ)) (ρ^w₀.m)
      (ρ^(-w₀.q)) (ρ^(-1:ℝ)) (ρ^(w₀.q+3)) := by
    intro y hy
    refine steps hl hb hg hk he hc hs h₀ w₀.index hw hF (by positivity) (by positivity)
      hv (by positivity) ?_ ?_ (by positivity) (width hr _) ?_
    · rw [rescale_fee hr.1]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hf).trans hd'
    · exact (mul_le_of_le_one_right hδ.le
        (Real.rpow_le_one hr.1.le hr.2 h.positive.le)).trans (min_le_right _ _)
    linarith [norm_le_bracket y,bracket_ge_one y]
  refine ⟨h₁,?_⟩
  intro y hy r hr₁ hB
  exact descend (h₁ y hy.le) (hl.density _ ht.le) hw (by have := w₀.index; omega)
    hk' hP (by positivity) (width hr _) (hbase T ht.le y hy) hr₁ hB

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
