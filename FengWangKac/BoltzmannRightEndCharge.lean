import FengWangKac.BoltzmannRightEndClock

/-! # The relative cost of passing from a radius to its dyadic half -/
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
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem scale_charge (hν : 0 < ν) (hd : 0 < d) (hK : 0 < K) (i : ℕ)
    (hp : m/2 * ((1-ratio ν)*waitAt ν d K i) ≤ B*MassTime.radius i^(κ+ν)) :
    (MassTime.radius (i+1))^(-κ)*(128*m) ≤ K*(price κ ν d*B) := by
  have h := sub_pos.mpr (ratio_mem hν).2
  have hi := radius_pos i
  have hj := radius_pos (i+1)
  have h₀ : m*((1-ratio ν)*d) ≤ 2*K*B*MassTime.radius i^κ := by
    rw [Real.rpow_add hi] at hp
    unfold waitAt at hp
    field_simp at hp
    linarith only [hp]
  rw [← twice i, Real.mul_rpow (by norm_num) hj.le] at h₀
  rw [Real.rpow_neg hj.le,price]
  field_simp
  linarith only [h₀]

theorem charge_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*cost γ ν₀ G*d ≤ 1) (hK : 1 ≤ K)
    (hw : ∀ L ≥ (0:ℝ),
      (∀ z ∈ Ioc (s+ratio ν₀*waitAt ν₀ d K i) (s+waitAt ν₀ d K i),
        L ≤ CapMass.peak (u z) (MassTime.radius i)) →
      L*((1-ratio ν₀)*waitAt ν₀ d K i) ≤ B*MassTime.radius i^(κ+ν₀))
    (hp : ∀ t ∈ Icc s (s+waitAt ν₀ d K i), Kato.Budget (u t) (MassTime.radius i) κ K)
    (ht : t ∈ Icc s (s+ratio ν₀*waitAt ν₀ d K i)) :
    Kato.Budget (u t) (MassTime.radius (i+1)) κ
      (K+K*(price κ ν₀ d*B)) := by
  let a := waitAt ν₀ d K i
  have hK' := one_pos.trans_le hK
  have ha := wait_pos hd hK' ν₀ i
  have ha' := mul_le_of_le_one_left ha.le (ratio_mem hb.exponent.1).2.le
  have hr := radius_pos i
  have ht' := hs.trans ht.1
  have hd' := hl.density t ht'
  have hM : 0 ≤ CapMass.peak (u t) (MassTime.radius i) := by
    obtain ⟨x,hx⟩ := exists_peak hl ht' hr (radius_one i)
    exact (CapMass.cap_nonneg hd' _ _).trans_eq hx.eq.symm
  have hh := hw _ (div_nonneg hM (by norm_num : (0:ℝ) ≤ 2)) (fun z hz => by
    have htz := ht.2.trans hz.1.le
    have hu : z-t ≤ a := by linarith only [ht.1,hz.2]
    have hcost := cost_nn (ν₀ := ν₀) S.soft (zero_le_one.trans hG.size)
    have he' : 2*cost γ ν₀ G*K*(z-t) ≤ MassTime.radius i^ν₀ := by
      refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
      unfold a waitAt
      rw [mul_assoc, mul_div_cancel₀ _ hK'.ne']
      exact (mul_assoc _ _ _).symm.trans_le (mul_le_of_le_one_left (by positivity) hc)
    have hp' := persistence hl hb hν he hk hG ht' htz hr (radius_one i) hK'.le he'
      (fun y hy => hp _ (Icc_subset_Icc ht.1 hz.2 hy))
    linarith only [hp'])
  intro x
  have h₁ := CriticalTrace.increment hd' hk (radius_pos (i+1)) x
  rw [twice] at h₁
  exact h₁.trans (add_le_add (hp t ⟨ht.1,ht.2.trans (add_le_add_left ha' s)⟩ x)
    ((mul_le_mul_of_nonneg_left (peak_ball hd' hr x) (by have := radius_pos (i+1); positivity)).trans
      (scale_charge hb.exponent.1 hd hK' i hh)))

theorem charge (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*cost γ ν₀ G*d ≤ 1) (hK : 1 ≤ K)
    (hw : Payments u s κ ν₀ d n Z₁) (hi : i < n)
    (hp : ∀ t ∈ Icc s (s+waitAt ν₀ d K i), Kato.Budget (u t) (MassTime.radius i) κ K)
    (ht : t ∈ Icc s (s+ratio ν₀*waitAt ν₀ d K i)) :
    Kato.Budget (u t) (MassTime.radius (i+1)) κ
      (K+K*(price κ ν₀ d*(Z₁ (waitAt ν₀ d K i)-Z₁ (ratio ν₀*waitAt ν₀ d K i)))) :=
  charge_at hl hb hν he hk hG hs hd hc hK (hw.pay i hi _ ⟨wait_pos hd
    (one_pos.trans_le hK) ν₀ i,wait_le hd hK ν₀ i⟩) hp ht

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
