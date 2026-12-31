import FengWangKac.BoltzmannMassTimeWeak

/-! # Global and local regularity criteria in terms of concentration intervals -/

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

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : ¬ Test u (-γ-2) T := by
  intro h
  obtain ⟨j,hj,K,hK⟩ := gain hl hb hc ht.1.le h
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn (hK.trace hl ht.1.le (by linarith) hj n)

/-- One may use a different interval, exponent, and bound at each
starting time. No height envelope enters the concentration test. -/
theorem test_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ s > 0, Test u (-γ-2) s) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  refine ⟨fun h => ?_,fun h s hs => from_weak hl hs.le ⟨P₂.pos,P₂.sub⟩
    ((RadialTrace.finite_iff hl hf hb hg hd hc).mpr h s hs)⟩
  apply CapMass.global_of_trace hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))
  intro t ht n _
  obtain ⟨j,hj,K,hK⟩ := gain hl hb hc ht.le (h t ht)
  exact hK.trace hl ht.le (by linarith) hj n

theorem test_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ s > 0, Test u (-γ-2) s) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  RightPeak.chaos hl hf hb hg hd hc ((weak_iff hl hf hb hg hd hc).mpr
    ((test_iff hl hf hb hg hd hc).mp h))

theorem test_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    Test u (-γ-2) T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  obtain ⟨n,hn⟩ := SliceBound.admissible S hb hc
  refine ⟨fun h => ?_,fun h => from_weak hl ht.le ⟨P₂.pos,P₂.sub⟩
    ((RadialTrace.finite_at hl hb hc he ht).mpr h)⟩
  rw [SliceBound.regular_iff hl hb hc he ht,SliceBound.height_power hl hb rfl
    (by linarith : 2 ≤ -(γ+ν₀)) hn ht (SliceBound.nonpersistent S φ hb hc he T)]
  exact gain hl hb hc ht.le h

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
