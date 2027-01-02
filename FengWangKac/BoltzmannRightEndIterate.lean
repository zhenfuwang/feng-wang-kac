import FengWangKac.BoltzmannRightEndCharge

/-! # Dyadic pressure iteration with disjoint observation intervals -/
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

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*cost γ ν₀ G*d ≤ 1)
    (hw : Payments u s κ ν₀ d n Z₁) (hi : i ≤ n) :
    ∃ K ≥ (1:ℝ),
      Real.log K ≤ price κ ν₀ d*(Z₁ d-Z₁ (waitAt ν₀ d K i)) ∧
      ∀ t ∈ Icc s (s+waitAt ν₀ d K i), Kato.Budget (u t) (MassTime.radius i) κ K := by
  have hv := hb.exponent.1
  have hr := ratio_mem hv
  have hp := price_pos hv hd κ
  induction i with
  | zero =>
    refine ⟨1,le_rfl,by simp [waitAt,MassTime.radius],?_⟩
    intro t ht x
    simpa [MassTime.radius] using CriticalTrace.pressure_one (hl.density t (hs.trans ht.1)) hk x
  | succ i ih =>
    obtain ⟨K,hK,hlg,hp'⟩ := ih (by omega)
    have hK' := one_pos.trans_le hK
    let a := waitAt ν₀ d K i
    have ha : a ∈ Icc 0 d := ⟨(wait_pos hd hK' ν₀ i).le,wait_small hd hK hv i⟩
    have hr' := mul_le_of_le_one_left ha.1 hr.2.le
    have ha' : ratio ν₀*a ∈ Icc 0 d := ⟨mul_nonneg hr.1.le ha.1,hr'.trans ha.2⟩
    let w := price κ ν₀ d*(Z₁ a-Z₁ (ratio ν₀*a))
    have hw' : 0 ≤ w := mul_nonneg hp.le (sub_nonneg.mpr (hw.mono ha' ha hr'))
    let B := K+K*w
    have hb' : K ≤ B := le_add_of_nonneg_right (mul_nonneg hK'.le hw')
    have hB := hK.trans hb'
    have hnext := wait_next hd hK' hb' ν₀ i
    refine ⟨B,hB,?_,fun t ht => charge hl hb hν he hk hG hs hd hc hK hw
      (by omega : i < n) hp' (Icc_subset_Icc_right (add_le_add_left hnext s) ht)⟩
    have hh : Real.log B ≤ Real.log K+w := by
      have heq : B = K*(w+1) := by unfold B; ring
      rw [heq,Real.log_mul hK'.ne' (by positivity)]
      exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos (by positivity : 0 < w+1)).trans_eq
        (by ring))
    have hm := hw.mono (show waitAt ν₀ d B (i+1) ∈ Icc 0 d from
      ⟨(wait_pos hd (one_pos.trans_le hB) ν₀ (i+1)).le,wait_small hd hB hv (i+1)⟩) ha' hnext
    change Real.log K ≤ price κ ν₀ d*(Z₁ d-Z₁ a) at hlg
    unfold w at hh
    linarith only [hh,hlg,mul_le_mul_of_nonneg_left hm hp.le]

theorem pressure_bound (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*cost γ ν₀ G*d ≤ 1)
    (hw : Payments u s κ ν₀ d n Z₁) :
    Kato.Budget (u s) (MassTime.radius n) κ (exp (price κ ν₀ d*(Z₁ d-Z₁ 0))) := by
  obtain ⟨K,hK,hlg,h⟩ := iterate hl hb hν he hk hG hs hd hc hw (le_refl n)
  have hK' := one_pos.trans_le hK
  have h₀ := wait_pos hd hK' ν₀ n
  have h₁ := hw.mono (left_mem_Icc.mpr hd.le) ⟨h₀.le,wait_small hd hK hb.exponent.1 n⟩ h₀.le
  intro x
  refine (h s ⟨le_rfl,le_add_of_nonneg_right h₀.le⟩ x).trans ((Real.log_le_iff_le_exp hK').mp ?_)
  exact hlg.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) (price_pos hb.exponent.1 hd κ).le)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
