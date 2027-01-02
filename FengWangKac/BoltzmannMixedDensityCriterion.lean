import FengWangKac.BoltzmannMixedDensityOften

/-! # Regularity from a finite weak time distribution at fixed space radii and heights -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

def Test (u : ℝ → Velocity → ℝ) (T P α q : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X > (0:ℝ), Distribution u s T P α q X

def index (γ ν P q : ℝ) := 3-(3+γ+ν)*P+ν/q

theorem necessary (hl : S.Limit φ u) (ht : 0 < T)
    (hp : 1 < P) (ha : α ∈ Ico (0:ℝ) 2) (hq : 0 < q)
    (h : Partial.LocallyBounded u T) : Test u T P α q := by
  obtain ⟨d,hd,M,hM,hm⟩ := h
  let s := max 0 (T-d/2)
  have hs : s ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (by linarith)⟩
  let K := max (M^P*(π*4/3)) (M^(P-1))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨s,hs,K^q*(T-s),mul_pos (by positivity) (sub_pos.mpr hs.2),?_⟩
  intro R hR L hL A hA
  let E := above u s T P R L (A*R^α)
  rcases E.eq_empty_or_nonempty with he|⟨t,htt,x,hx⟩
  · rw [show above u s T P R L (A*R^α) = ∅ from he,measureReal_empty,mul_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hs.2.le)
  have hf := hl.density t (hs.1.trans htt.1.le)
  have hw := weak_balls_of_bound hf (hm t (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hd,(le_max_right _ _).trans_lt htt.1,htt.2])) hM hp ha
  have hA' : A ≤ K := (lt_of_mul_lt_mul_right
    (hx.trans_le (hw _ hR x _ hL)) (Real.rpow_nonneg hR.le α)).le
  have he := measureReal_mono (μ := volume) (show E ⊆ Ioo s T from fun _ he => he.1)
    measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hs.2.le] at he
  exact mul_le_mul (Real.rpow_le_rpow hA.le hA' hq.le) he measureReal_nonneg (by positivity)

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T)
    (hp : 1 < P) (hq : 0 < q) (htq : 1 < P*q)
    (ha : index γ ν₀ P q ∈ Ico (0:ℝ) 2) :
    Test u T P (index γ ν₀ P q) q ↔ Partial.LocallyBounded u T := by
  refine ⟨?_,necessary hl ht hp ha hq⟩
  rintro ⟨s,hs,X,hX,h⟩
  obtain ⟨Y,_,hY⟩ := h.tail hl hs.1 hp hq hX
  exact hY.regular hl hb hc hs.1 hs.2 (by unfold index; ring) hq htq ha.2

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
