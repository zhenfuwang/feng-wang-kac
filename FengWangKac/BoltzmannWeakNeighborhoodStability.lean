import FengWangKac.BoltzmannWeakNeighborhoodContinue

/-! # Global stability under joint perturbations with one distribution bound and one moment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem stability (hq₀ : Regular b γ₁ q₀) (hr₀ : Late.Bounded q₀)
    (heq : Tendsto (fun t => velocityL1 (q₀ t) (equilibriumDensity (q₀ 0))) atTop (𝓝 0))
    (h₁ : VerySoft γ₁) (hlt : γ₀ < γ₁) (hgt : γ₁ < γ₂)
    (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁, ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ+ν₀ < -2 →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ →
        velocityL1 f (q₀ 0) ≤ δ →
        ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
          ∀ t ≥ 0, Decay (q t) P X ∧ velocityL1 (q t) (q₀ t) ≤ ε := by
  obtain ⟨n,hn⟩ := common h₀ h₂ hle hb hc hp hq
  obtain ⟨U,hU,hr⟩ := hr₀
  have hH : 0 < 3+γ₀+ν₀ := by linarith only [h₀.1,hb.exponent.1]
  have hP : 3 < P := (show 3 ≤ 3/(3+γ₀+ν₀) by
    rw [le_div_iff₀ hH]
    linarith only [hc]).trans_lt ((div_lt_iff₀ hH).mpr hp)
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,ha,hx⟩ := allowance hP W₀ (U^(P-1))
  obtain ⟨R,B,K,V,hV,hh⟩ := hn X hX N₀
  have hv := zero_lt_one.trans_le hV
  refine ⟨X,hX,fun ε hε => ?_⟩
  let d := min ε (V^(1-P))
  have hd : 0 < d := lt_min hε (by positivity)
  have hd' : d ≤ V^(1-P) := min_le_right _ _
  obtain ⟨s,hs,η,hη,hh'⟩ := horizon hq₀ hU hr ha heq hb R B K V N₀ n hd hd'
  obtain ⟨δ,hδ,hδ'⟩ := track hq₀ hb h₁ h₀ hs hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hδ',mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hgt)] with γ ht hg hg'
  intro Λ C a L f hf hγ hc' hgap hsq hw hN hdist
  have he : γ ∈ Icc γ₀ γ₂ := ⟨le_of_lt hg,le_of_lt hg'⟩
  have hp' : 3 < P*(3+γ+ν₀) := hp.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [he.1]) (by linarith only [hP]))
  obtain ⟨S⟩ := scheme_exists hf hb hγ hgap hsq hc'.le
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have hf' : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hi := hx hf' hw
  have h := hh γ he
  have htrack : ∀ ⦃T c C a A L : ℝ⦄ ⦃u₀ : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u₀ T c C a A L → u₀ 0 = f →
      ∀ t ∈ Icc 0 T, velocityL1 (u₀ t) (q₀ t) ≤ d := by
    intro T c C a A L u₀ hu hi'
    exact hh' h hl hu hi' hi hN (ht hγ he.1 hu (by rwa [hi']))
  obtain ⟨q,h₃,h₄,h₅⟩ := along h hl hb hf hgap hsq hc' hp' hi hN hq₀ hU hr ha hd' htrack
  exact ⟨q,h₃,h₄,fun t ht => ⟨(h₅ t ht).1,(h₅ t ht).2.trans (min_le_left _ _)⟩⟩

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
