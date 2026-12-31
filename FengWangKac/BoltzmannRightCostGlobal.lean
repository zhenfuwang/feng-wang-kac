import FengWangKac.BoltzmannRightCostBounded

/-! # One-sided density potential tests for classical regularity and uniform chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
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
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

theorem test_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ s > 0, Test u (-γ-2) ν₀ s) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    apply CapMass.global_of_trace hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))
    intro t ht n _
    obtain ⟨j,hj,K,hK⟩ := (h t ht).gain hl hb hc ht.le
    exact hK.trace hl ht.le (by linarith) hj n
  rintro ⟨q,hq,_,ha⟩ s hs
  obtain ⟨B,hB⟩ := (hq (s+1) (by positivity)).2
  have hA : -γ-2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [S.below],by linarith only [S.soft.1]⟩
  refine from_bounds hl hs.le (lt_add_one s) hA (lt_max_of_lt_left one_pos : 0 < max 1 B) ?_ ν₀
  intro t ht
  have ht' : t ∈ Icc 0 (s+1) := ⟨hs.le.trans ht.1.le,ht.2⟩
  exact (ha t ht'.1).mono fun v hv => hv.trans_le ((hB t ht' v).trans (le_max_right _ _))

theorem test_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ s > 0, Test u (-γ-2) ν₀ s) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  RightPeak.chaos hl hf hb hg hd hc ((weak_iff hl hf hb hg hd hc).mpr
    ((test_iff hl hf hb hg hd hc).mp h))

theorem test_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    Test u (-γ-2) ν₀ T ↔ T ∈ smoothTimes u := by
  refine ⟨regular hl hb hc he ht,fun h => ?_⟩
  have hh : LocallyBounded u T := by
    by_contra h'
    exact h.2 ⟨ht,h'⟩
  obtain ⟨d,hd,M,hM,hm⟩ := hh
  have hA : -γ-2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [S.below],by linarith only [S.soft.1]⟩
  refine from_bounds hl ht.le (lt_add_of_pos_right T (half_pos hd)) hA hM ?_ ν₀
  intro t hh
  apply hm
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh.1.le)]
  linarith only [hh.2,hd]

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
