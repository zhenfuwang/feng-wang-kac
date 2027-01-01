import FengWangKac.BoltzmannLeftPeakTypeII
import FengWangKac.BoltzmannRenewalLocation

/-! # Type II concentration is necessary for finite lifespan or failure of uniform chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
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

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : TypeII u (-γ-2) T := by
  apply singular hl hb hc ht.1
  intro hh
  obtain ⟨M,hM,hm⟩ := (regular_height_iff hl hb hc.le ht.1).mp hh
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  have hu := CapMass.of_bounded (hl.density T ht.1.le) hm hM (le_refl 3)
  exact hn (hu.trace hl ht.1.le (by linarith) (by linarith [S.soft.1,hb.exponent.1]) n)

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > 0, ¬ TypeII u (-γ-2) T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← CapMass.slice_iff hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))]
  constructor
  · intro h t ht
    have hh := not_not.mp ((type_iff hl hb hc ht).not.mp (h t ht))
    obtain ⟨M,_,hm⟩ := (regular_height_iff hl hb hc.le ht).mp hh
    exact ⟨M,hm⟩
  intro h t ht
  obtain ⟨M,hm⟩ := h t ht
  exact regular ((regular_height_iff hl hb hc.le ht).mpr
    ⟨max M 0,le_max_right _ _,hm.mono fun _ hv => hv.trans (le_max_left _ _)⟩) _

/-- Only times up to which pointwise entropic chaos already holds have to
be tested. Failure would require both a left Type II singularity and a
loss of logarithmic control on the right. -/
theorem loss_of_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), TypeII u (-γ-2) T ∧ ¬ LogPeak.LogBound u (-γ-2) T ∧
      (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      (∀ t ∈ Ioo 0 T, CompactChaos.Window.Chaos (particles hf.slice hb.folded S.soft) u t T) ∧
      ∀ (P : Scheme b γ f) (ψ : ℕ → ℕ), P.Limit ψ u → Renewal.Breakdown P ψ T := by
  obtain ⟨T,hT,_,hp,hh,he⟩ := Renewal.concentrated hl hf hb
    (by linarith only [S.soft.1,hc]) S.soft hg hd hc hn
  exact ⟨T,hT.1,singular hl hb hc hT.1 hT.2,fun hu => hT.2 ((regular_def hT.1).mp
    ((Superlevel.log_at hl hb hc hT.1).mp hu)),hp,hh,he⟩

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > 0, (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      ¬ TypeII u (-γ-2) T) : UniformChaos (particles hf.slice hb.folded S.soft) u := by
  by_contra hn
  obtain ⟨T,hT,ht,_,hp,_,_⟩ := loss_of_chaos hl hf hb hg hd hc hn
  exact h T hT hp ht

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
