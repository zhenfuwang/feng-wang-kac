import FengWangKac.BoltzmannWeightedRowPrice
import FengWangKac.BoltzmannOsgoodWeak

/-! # Control by a product of the time cost and a translated density potential -/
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
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

open PolynomialLimit WeightedEndpoint

theorem integrated (hl : S.Limit φ u) (hs : 0 ≤ s) (hi : IntegrableOn Z (Ioc s t))
    (h : ∀ᵐ a ∂volume.restrict (Ioc s t), 0 ≤ Z a ∧ Turns b γ (u a) (Z a)) :
    ShortControl b γ u s t := by
  suffices FarControl b γ u s t from this.short hl hs
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(∫ a in Ioc s t, Z a))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨Z,hi,by linarith only [hN.trans_le (Nat.cast_le.mpr hn)],?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with a ha ha'
  exact ⟨ha.1,ha.2.far (hl.density _ (hs.trans ha'.1.le)) _⟩

theorem weighted_control (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (ht : s ≤ t) (hν : ν₀ < 1)
    (hA : A = -γ-2-ν₀) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hv : ν₀ < splitExponent A κ)
    (hi : IntegrableOn (fun r => WeightedEndpoint.major 0 S φ r * Z r^A) (Ioc s t))
    (h : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 < Z r ∧
      PotentialBound (-2-ν₀-κ) (u r) (WeightedEndpoint.major 0 S φ r * Z r^κ)) :
    ShortControl b γ u s t := by
  obtain ⟨N,hN,h₀⟩ := estimate hl hb hν t hA hκ he hu hv
  have hm := Ioc_subset_Ioc_left (b := t) hs
  apply integrated hl hs (hi.const_mul N)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono hm (le_refl (volume : Measure ℝ)))
      (finite_cost 21 S φ (hs.trans ht))] with r hr hr' hF
  exact ⟨mul_nonneg hN (mul_nonneg (major_pos _ _ _ _).le (Real.rpow_nonneg hr.1.le _)),
    h₀ r (hm hr') hF (Z r) hr.1 hr.2⟩

theorem mixed (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (ht : s ≤ t) (hν : ν₀ < 1)
    (hA : A = -γ-2-ν₀) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hv : ν₀ < splitExponent A κ)
    (hi : IntegrableOn (fun r => WeightedEndpoint.major 0 S φ r ^ (1-A/κ) * Z r^(A/κ))
      (Ioc s t))
    (h : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 < Z r ∧
      PotentialBound (-2-ν₀-κ) (u r) (Z r)) : ShortControl b γ u s t := by
  let F := WeightedEndpoint.major 0 S φ
  let Y := fun r => (Z r / F r) ^ κ⁻¹
  have hF (r) : 0 < F r := major_pos _ _ _ r
  apply weighted_control (Z := Y) hl hb hs ht hν hA hκ he hu hv
  · refine hi.congr ?_
    filter_upwards [h] with r hr
    change F r ^ (1-A/κ) * Z r^(A/κ) = F r * ((Z r/F r) ^ κ⁻¹) ^ A
    rw [← Real.rpow_mul (div_pos hr.1 (hF r)).le,show κ⁻¹*A = A/κ by ring,
      Real.div_rpow hr.1.le (hF r).le,Real.rpow_sub (hF r),Real.rpow_one]
    ring
  filter_upwards [h] with r hr
  unfold Y
  have hd := div_pos hr.1 (hF r)
  rw [Real.rpow_inv_rpow hd.le hκ.ne',show WeightedEndpoint.major 0 S φ r = F r by rfl,
    mul_div_cancel₀ _ (hF r).ne']
  exact ⟨Real.rpow_pos_of_pos hd _,hr.2⟩

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
