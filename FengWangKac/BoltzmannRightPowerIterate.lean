import FengWangKac.BoltzmannRightPowerSchedule

/-! # Controlling a power of the truncated pressure from above -/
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

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*RightEnd.cost γ ν₀ G*d ≤ 1)
    (hq : q ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) (hw : Schedule u s κ ν₀ d q M n Z₁)
    (hbudget : 1+RightEnd.price κ ν₀ d*(Z₁ d-Z₁ 0) ≤ M^q) (hi : i ≤ n) :
    ∃ K ≥ (1:ℝ),
      K^q ≤ 1+RightEnd.price κ ν₀ d*(Z₁ d-Z₁ (waitAt ν₀ d K i)) ∧
      ∀ t ∈ Icc s (s+waitAt ν₀ d K i), Kato.Budget (u t) (MassTime.radius i) κ K := by
  have hv := hb.exponent.1
  have hr := ratio_mem hv
  have hp := RightEnd.price_pos hv hd κ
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
    have hKM := restriction hw.mono hd hK hv hq.1 hlg hbudget hM
    let w := RightEnd.price κ ν₀ d*((Z₁ a-Z₁ (ratio ν₀*a))/K^q)
    have hw' : 0 ≤ w := mul_nonneg hp.le (div_nonneg (sub_nonneg.mpr (hw.mono ha' ha hr')) (by positivity))
    let B := K+K*w
    have hb' : K ≤ B := le_add_of_nonneg_right (mul_nonneg hK'.le hw')
    have hB := hK.trans hb'
    have hnext := wait_next hd hK' hb' ν₀ i
    refine ⟨B,hB,?_,fun t ht => charge_at hl hb hν he hk hG hs hd hc hK
      (hw.pay i (by omega) K ⟨hK,hKM⟩) hp'
      (Icc_subset_Icc_right (add_le_add_left hnext s) ht)⟩
    have hh := power_step hq.2 hK' hp.le (sub_nonneg.mpr (hw.mono ha' ha hr'))
    have hm := hw.mono (show waitAt ν₀ d B (i+1) ∈ Icc 0 d from
      ⟨(wait_pos hd (one_pos.trans_le hB) ν₀ (i+1)).le,wait_small hd hB hv (i+1)⟩) ha' hnext
    change K^q ≤ 1+RightEnd.price κ ν₀ d*(Z₁ d-Z₁ a) at hlg
    change B^q ≤ K^q+RightEnd.price κ ν₀ d*(Z₁ a-Z₁ (ratio ν₀*a)) at hh
    linarith only [hh,hlg,mul_le_mul_of_nonneg_left hm hp.le]

theorem pressure (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hG : Charges b ν₀ G)
    (hs : 0 ≤ s) (hd : 0 < d) (hc : 2*RightEnd.cost γ ν₀ G*d ≤ 1)
    (hq : q ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) (hw : Schedule u s κ ν₀ d q M n Z₁)
    (hbudget : 1+RightEnd.price κ ν₀ d*(Z₁ d-Z₁ 0) ≤ M^q) :
    Kato.Budget (u s) (MassTime.radius n) κ M := by
  obtain ⟨K,hK,hk',h⟩ := iterate hl hb hν he hk hG hs hd hc hq hM hw hbudget (le_refl n)
  have hh := restriction hw.mono hd hK hb.exponent.1 hq.1 hk' hbudget hM
  have ha := wait_pos hd (one_pos.trans_le hK) ν₀ n
  exact fun x => (h s ⟨le_rfl,le_add_of_nonneg_right ha.le⟩ x).trans hh

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
