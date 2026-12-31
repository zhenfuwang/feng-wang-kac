import FengWangKac.BoltzmannHSUaoChange

/-! # A one-sided angular estimate uniform in the smoothing radius -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

variable {J : ℝ}

def charge (ψ h : Velocity → ℝ) (δ : ℝ) (e : Event) :=
  remoteLoss ψ h δ e + nearLoss ψ h δ e

theorem charge_meas (ha : Measurable ψ) (hf : Measurable h) (δ : ℝ) :
    Measurable (charge ψ h δ) :=
  (remoteLoss_meas ha hf _).add (nearLoss_meas ha hf _)

theorem charge_nn (ha : ∀ v, 0 ≤ ψ v) (hh : ∀ v, 0 ≤ h v) (δ : ℝ) (e : Event) :
    0 ≤ charge ψ h δ e :=
  add_nonneg (remoteLoss_nn ha _ _ _) (nearLoss_nn hh _ _ _)

structure Affordable (n : ℕ) (κ δ ε M J : ℝ) : Prop extends Setup n δ ε where
  small : δ^(κ+3-ε) * nearPrice κ n M * J ≤ 1

theorem affordable (hn : 3 ≤ ε * ((n:ℝ)+1)) (he : 0 < ε) (hu : ε < κ+3) (M J : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Affordable n κ δ ε M J := by
  have hx := sub_pos.mpr hu
  have ht : Tendsto (fun δ : ℝ => δ^(κ+3-ε)*nearPrice κ n M*J) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const 0 (κ+3-ε)
      (Or.inr hx.le)).continuousWithinAt (s := Ioi 0)
    simpa only [Real.zero_rpow hx.ne',zero_mul] using
      ((hh.tendsto.mul_const (nearPrice κ n M)).mul_const J)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds zero_lt_one)] with δ hd hd' h
  exact ⟨⟨hd,hd'.le,he,hn⟩,h.le⟩

structure Admissible (n : ℕ) (h ϕ : Velocity → ℝ) (δ K M : ℝ) : Prop where
  unit : UnitTest ϕ
  low : Low (pull (kernel (n+1) δ) ϕ) h δ K
  bounded : 0 ≤ M
  control : ∀ y, ϕ y * spread (kernel (n+1) δ) h y ≤ M

def coefficient (K : ℝ) := 2*(2+K)+1

theorem coefficient_pos (hK : 0 ≤ K) : 0 < coefficient K := by unfold coefficient; linarith

theorem charge_control (hf : LogSlice h c C a A L) (hγ : VerySoft γ)
    (hi : information h ≤ H) (hH : 1 ≤ H) (ha : Admissible n h ϕ δ K M)
    (hj : Tame n J) (hd : Affordable n γ δ ε M J) (hs : FoldAngle s) :
    Expected ((spinLaw γ).prod volume)
      (fun z => charge (pull (kernel (n+1) δ) ϕ) h δ (eventAt z.2 s z.1))
      (coefficient K * H * s) := by
  have h₁ := ha.low.loss hf hγ hi hH hs
  have h₂ := hj.near hf hγ hi hH ha.unit hd.toSetup ha.bounded ha.control hs
  refine (h₁.add h₂).trans ?_
  unfold coefficient
  linarith only [mul_le_mul_of_nonneg_right hd.small
    (mul_nonneg (zero_le_one.trans hH) hs.1.le)]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
