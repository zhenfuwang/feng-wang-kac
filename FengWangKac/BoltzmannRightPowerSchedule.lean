import FengWangKac.BoltzmannRightEndIntegral

/-! # Relative pressure increments with a power of the observation time -/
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
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

/-- At pressure K the observation time has a factor 1/K. The time
weight below converts that shortening to a factor K^(-q). -/
structure Schedule (u : ℝ → Velocity → ℝ) (s κ ν d q M : ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop where
  mono : MonotoneOn W (Icc 0 d)
  pay : ∀ i < n, ∀ K ∈ Icc (1:ℝ) M, ∀ L ≥ (0:ℝ),
    (∀ t ∈ Ioc (s+ratio ν*waitAt ν d K i) (s+waitAt ν d K i),
      L ≤ CapMass.peak (u t) (MassTime.radius i)) →
    L*((1-ratio ν)*waitAt ν d K i) ≤
      ((W (waitAt ν d K i)-W (ratio ν*waitAt ν d K i))/K^q)*MassTime.radius i^(κ+ν)

theorem power_step (hq : q ≤ 1) (hK : 0 < K) (hp : 0 ≤ P) (hw : 0 ≤ W) :
    (K+K*(P*(W/K^q)))^q ≤ K^q + P*W := by
  let w := P*(W/K^q)
  have h := Real.rpow_pos_of_pos hK q
  have hn : 0 ≤ w := by unfold w; positivity
  have ha : (1+w)^q ≤ 1+w := by
    simpa using Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hn :
      (1:ℝ) ≤ 1+w) hq
  rw [show K+K*(P*(W/K^q)) = K*(1+w) by unfold w; ring,
    Real.mul_rpow hK.le (by positivity)]
  refine (mul_le_mul_of_nonneg_left ha h.le).trans_eq ?_
  unfold w
  field_simp

theorem restriction (hw : MonotoneOn Z₁ (Icc 0 d))
    (hd : 0 < d) (hK : 1 ≤ K) (hν : 0 < ν) (hq : 0 < q)
    (hk : K^q ≤ 1+RightEnd.price κ ν d*(Z₁ d-Z₁ (waitAt ν d K i)))
    (hm : 1+RightEnd.price κ ν d*(Z₁ d-Z₁ 0) ≤ M^q) (hM : 0 ≤ M) :
    K ≤ M := by
  have ha := wait_pos hd (one_pos.trans_le hK) ν i
  have h := hw (left_mem_Icc.mpr hd.le) ⟨ha.le,wait_small hd hK hν i⟩ ha.le
  exact (Real.rpow_le_rpow_iff (zero_le_one.trans hK) hM hq).mp
    (hk.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h _)
      (RightEnd.price_pos hν hd κ).le)).trans hm))

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
