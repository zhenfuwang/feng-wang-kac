import FengWangKac.BoltzmannBalanceTailTime

/-! # Mixed weak estimates on a subsequence imply global regularity and uniform chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

theorem test_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) (hT : 0 < T) :
    Test u T P Q ↔ LocallyBounded u T := by
  refine ⟨?_,fun h => of_local hT h hP hq⟩
  rintro ⟨U,hU,B,hb'⟩
  by_contra hh
  have hd := duration_limit hl hb hc hP hp hq hu hT hh hU.2
  obtain ⟨H,h₁,h₂⟩ := (hb'.and_eventually (hd.eventually (eventually_gt_atTop B))).exists
  exact h₁.not_gt h₂

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) :
    (∀ T > (0:ℝ), Test u T P Q) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((test_iff hl hb hc hP hp hq hu ht).mp (h t ht)) _
  intro h t ht
  exact of_local ht (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht))) hP hq

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Test u T P Q) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  refine LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he => ?_)
  exact LeftPeak.regular ((test_iff hl hb hc hP hp hq hu ht).mp (h t ht he)) _

theorem failure (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ P Q : ℝ, 3 < P → 0 ≤ exponent γ P → 0 < Q → Q*ν₀ < P*(3+γ+ν₀)-3 →
      ∀ U < T, Tendsto (fun H => H*volume.real (eventsAt u U T P Q H)) atTop atTop := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  exact ⟨T,hT,hp,fun _ _ ha ha' hq hu _ hU => duration_limit hl hb hc ha ha' hq hu hT
    ((LeftPeak.type_iff hl hb hc hT).mp hs) hU⟩

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
