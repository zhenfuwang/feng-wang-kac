import FengWangKac.BoltzmannCappedLossTrade

/-! # Divergence of the scale average on every singular slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}
open Partial Partial.Smoothing CapMass CriticalTrace

open Partial.Smoothing

theorem cap_power (hl : S.Limit φ u) (ht : 0 ≤ t) (hC : 0 ≤ C) (hj : j < -γ) :
    ∀ᶠ n : ℕ in atTop, partialCost u γ n t ≤ C*n →
      CapMass.peak (u t) (MassTime.radius n) ≤ (MassTime.radius n)^j := by
  filter_upwards [(dyadic_small (sub_pos.mpr hj) (2^(-γ)*C)).eventually
    (ge_mem_nhds one_pos)] with n hn h
  have hp := pressure_bound hl ht (show 2 ≤ -γ by linarith only [S.soft.2]) hC le_rfl h
  have hr := radius_pos n
  refine (CapMass.peak_le (hp.cap (hl.density _ ht) (by linarith only [S.soft.2]) hr le_rfl)).trans ?_
  rw [Real.rpow_sub hr,← mul_div_assoc,div_le_iff₀ (by positivity)] at hn
  simpa only [one_mul] using hn

theorem regular_of_frequent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∃ᶠ n : ℕ in atTop, partialCost u γ n t ≤ C*n) : LocallyBounded u t := by
  let κ := -(γ+ν₀)
  have hk : 2 ≤ κ := by unfold κ; linarith only [hc]
  have hγ : κ < -γ := by unfold κ; linarith only [hb.exponent.1]
  have hk' : κ < 3 := by linarith only [hγ,S.soft.1]
  have hν : ν₀ ∈ Ioo (0:ℝ) 1 := ⟨hb.exponent.1,by linarith only [hc,S.soft.1]⟩
  obtain ⟨i,m,hi⟩ := CriticalTrace.indices (show κ ∈ Ico (2:ℝ) 3 from ⟨hk,hk'⟩) hν
  obtain ⟨j,hj,hj'⟩ := exists_between hγ
  obtain ⟨a,ha,ha'⟩ := exists_between hj
  apply (regular_def ht).mp
  apply (trade_at hl hb rfl hk ht hi).mp
  intro ε he
  have hv : Tendsto MassTime.radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨MassTime.radius_limit,Eventually.of_forall radius_pos⟩
  have hl' := hv.eventually (single_light hl ht.le
    (show 0 < a by linarith only [ha,hk]) ha' i one_pos)
  have h₁ := cap_power hl ht.le hC hj'
  have h₂ := small_weight (hi.pos hk) ha he (by positivity : 0 ≤ 2^κ*C)
  obtain ⟨n,hn,h₃,h₄,h₅⟩ := (h.and_eventually (h₁.and (hl'.and h₂))).exists
  refine ⟨MassTime.radius n,⟨radius_pos n,radius_one n⟩,1+(2^κ*C)*(n+1),
    le_add_of_nonneg_right (by positivity),pressure_bound hl ht.le hk hC hγ.le hn,fun x => ?_⟩
  exact (h₄ (h₃ hn) x).trans (by simpa only [one_mul] using h₅)

theorem singular_cost (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : t ∈ singular u) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C*n < partialCost u γ n t := by
  by_contra he
  exact ht.2 (regular_of_frequent hl hb hc ht.1 hC
    (show ∃ᶠ n : ℕ in atTop, partialCost u γ n t ≤ C*n by
      simpa only [not_eventually,not_lt] using he))

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
