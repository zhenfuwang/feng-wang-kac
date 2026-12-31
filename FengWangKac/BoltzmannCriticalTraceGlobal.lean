import FengWangKac.BoltzmannCriticalTraceTrade

/-! # A polynomial lower bound on concentration at every radius of a singular slice -/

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

theorem criterion (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    (∀ t > 0, Trade (u t) κ n m) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    apply CapMass.global_of_trace hl hf hb hg hd he hk
    intro t ht k _
    obtain ⟨j,hj,K,hK⟩ := trade_gain hl hb he hk ht hi (h t ht)
    exact hK.trace hl ht.le (by linarith) hj k
  intro h t ht
  obtain ⟨M,hM⟩ := (CapMass.slice_iff hl hf hb hg hd he hk).mpr h t ht
  have h' := CapMass.of_bounded (hl.density t ht.le)
    (hM.mono fun _ hv => hv.trans (le_max_left M 0)) (le_max_right M 0) (le_refl 3)
  exact of_trace (h'.trace hl ht.le (by linarith : 0 < κ)
    (by linarith [S.soft.1,hb.exponent.1]) n) m

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m)
    (ht : FiniteLife b γ f T) : ¬ Trade (u T) κ n m := by
  intro h
  obtain ⟨j,hj,K,hK⟩ := trade_gain hl hb he hk ht.1 hi h
  exact no_power hl hf hb hg hd he hk ht hj K hK

theorem lower (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m)
    (ht : FiniteLife b γ f T) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ B ≥ (1:ℝ), Budget (u T) r κ B →
      ∃ x, ε/B^m*r^κ < (1+‖x‖)^n * ∫ v in closedBall x r, u T v := by
  have hh := CriticalTrace.obstruction hl hf hb hg hd he hk hi ht
  unfold Trade Light at hh
  push_neg at hh
  obtain ⟨ε,hε,hh⟩ := hh
  refine ⟨ε,hε,fun r hr B hB h => ?_⟩
  obtain ⟨x,hx⟩ := hh r hr B hB h
  exact ⟨x,hx.trans_le (mul_le_mul_of_nonneg_left
    (sample_ball (hl.density T ht.1.le) hr.1 x) (by positivity))⟩

theorem trade_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T)
    (hi : CriticalTrace.Indices (-(γ+ν₀)) ν₀ n m) :
    Trade (u T) (-(γ+ν₀)) n m ↔ T ∈ smoothTimes u := by
  obtain ⟨k,hk⟩ := SliceBound.admissible S hb hc
  rw [SliceBound.regular_iff hl hb hc he ht,SliceBound.height_power hl hb rfl
    (by linarith : 2 ≤ -(γ+ν₀)) hk ht (SliceBound.nonpersistent S φ hb hc he T)]
  refine ⟨trade_gain hl hb rfl (by linarith) ht hi,?_⟩
  rintro ⟨j,hj,K,hK⟩
  exact of_trace (hK.trace hl ht.le (by linarith) hj n) m

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
