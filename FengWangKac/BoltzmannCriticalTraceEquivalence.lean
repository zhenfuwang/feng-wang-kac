import FengWangKac.BoltzmannCriticalTraceReverse

/-! # Critical summability and sublogarithmic subsequences characterize global solvability -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem thin_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    (∀ t > 0, Thin (u t) κ n m) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  refine ⟨fun h => (criterion hl hf hb hg hd he hk hi).mp fun t ht =>
    (h t ht).trade (hl.density _ ht.le) (by linarith) (hi.pos hk),fun h t ht => ?_⟩
  exact (from_classical hl hf hb hg hd he hk hi h ht
    (one_pos.trans (index_gt (hi.pos hk)))).thin

theorem summed_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    (∀ t > 0, Summed (u t) κ n (index m)) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  exact ⟨fun h => (thin_iff hl hf hb hg hd he hk hi).mp fun t ht => (h t ht).thin,
    fun h t ht => from_classical hl hf hb hg hd he hk hi h ht
      (one_pos.trans (index_gt (hi.pos hk)))⟩

theorem thin_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T)
    (hi : CriticalTrace.Indices (-(γ+ν₀)) ν₀ n m) :
    Thin (u T) (-(γ+ν₀)) n m ↔ T ∈ smoothTimes u := by
  have hk : 2 ≤ -(γ+ν₀) := by linarith
  rw [← trade_at hl hb hc he ht hi]
  refine ⟨fun h => h.trade (hl.density _ ht.le) (by linarith) (hi.pos hk),fun h => ?_⟩
  obtain ⟨j,hj,K,hK⟩ := trade_gain hl hb rfl hk ht hi h
  exact (from_growth hl ht.le hK (by linarith) hj hi.1 (one_pos.trans (index_gt (hi.pos hk)))).thin

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
