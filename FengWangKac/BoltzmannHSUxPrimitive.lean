import FengWangKac.BoltzmannHSUxMaster

/-! # A scalar comparison lemma with integrable time-dependent costs -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {Y P q : ℝ → ℝ}

def accumulated (Y : ℝ → ℝ) (t : ℝ) := ∫ y in Ioc 0 t, Y y

theorem accumulated_sub (hy : IntegrableOn Y (Ioc 0 T))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    accumulated Y t - accumulated Y s = ∫ y in Ioc s t, Y y := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
    (hy.mono_set (Ioc_subset_Ioc le_rfl (hst.trans ht)))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hy.mono_set (Ioc_subset_Ioc hs ht))
  have hh := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le (hs.trans hst)] at hh
  exact sub_eq_iff_eq_add'.mpr hh.symm

theorem accumulated_continuous (hy : IntegrableOn Y (Ioc 0 T)) (hT : 0 ≤ T) :
    ContinuousOn (accumulated Y) (Icc 0 T) := by
  have hh := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hy)
    (left_mem_uIcc (a := (0:ℝ)) (b := T))
  rw [uIcc_of_le hT] at hh
  exact hh.congr fun t ht => (intervalIntegral.integral_of_le ht.1).symm

theorem accumulated_mono (hy : IntegrableOn Y (Ioc 0 T))
    (h₀ : ∀ᵐ y ∂volume.restrict (Ioc 0 T), 0 ≤ Y y) :
    MonotoneOn (accumulated Y) (Icc 0 T) := by
  intro s hs t ht hst
  rw [← sub_nonneg,accumulated_sub hy hs.1 hst ht.2]
  exact integral_nonneg_of_ae (h₀.filter_mono
    (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc hs.1 ht.2))))

theorem backwards_FTC (hq : ContinuousOn q (Icc s t)) (hst : s ≤ t)
    (hd : ∀ x ∈ Ioo s t, DifferentiableAt ℝ q x)
    (hi : IntegrableOn Y (Ioc s t))
    (he : ∀ᵐ x ∂volume.restrict (Ioc s t), |deriv q x| ≤ Y x) :
    q s ≤ q t + ∫ x in Ioc s t, Y x := by
  have hb : ∀ᵐ x ∂volume.restrict (Ioc s t), ‖deriv q x‖ ≤ Y x := by
    simpa only [Real.norm_eq_abs] using he
  have hi' : IntegrableOn (deriv q) (Ioc s t) :=
    Integrable.mono' hi (measurable_deriv q).aestronglyMeasurable hb
  have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hq
    (fun x hx => (hd x hx).hasDerivAt.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi')
  rw [intervalIntegral.integral_of_le hst] at hh
  rw [← sub_le_iff_le_add',← neg_sub,← hh]
  exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le
    (norm_integral_le_of_norm_le hi hb))

theorem transport_chain (hq : ContinuousOn q (Icc 0 T)) (hT : 0 ≤ T)
    (hd : ∀ x ∈ Ioo 0 T, DifferentiableAt ℝ q x)
    (hn : ∀ x ∈ Icc 0 T, 0 ≤ q x)
    (hy : IntegrableOn Y (Ioc 0 T)) (h₀ : ∀ᵐ y ∂volume.restrict (Ioc 0 T), 0 ≤ Y y)
    (hp : IntegrableOn P (Ioc 0 T)) (hp₀ : ∀ y, 0 ≤ P y)
    (he : ∀ᵐ x ∂volume.restrict (Ioc 0 T),
      |deriv q x| ≤ r * Y x * q x + r * Y x * (1/4)^r + P x) :
    Chain q (accumulated Y) T r (accumulated P T + r * accumulated Y T * (1/4)^r) := by
  have hc : 0 ≤ accumulated Y T := integral_nonneg_of_ae h₀
  have hc' : 0 ≤ accumulated P T := integral_nonneg hp₀
  refine ⟨hn,hq,accumulated_continuous hy hT,accumulated_mono hy h₀,by positivity,?_⟩
  intro s t hs hst ht M hM
  have hsub : Ioc s t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc hs ht
  have hi : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have ho : Ioo s t ⊆ Ioo (0:ℝ) T := Ioo_subset_Ioo hs ht
  have hY := Integrable.const_mul (hy.mono_set hsub) (r:ℝ)
  have h₁ : IntegrableOn (fun x => r * Y x * M) (Ioc s t) := hY.mul_const _
  have h₂ : IntegrableOn (fun x => r * Y x * (1/4)^r) (Ioc 0 T) :=
    (Integrable.const_mul hy _).mul_const _
  have h₃ : IntegrableOn (fun x => r * Y x * (1/4)^r + P x) (Ioc 0 T) := h₂.add hp
  have h₄ := h₃.mono_set hsub
  refine (backwards_FTC (hq.mono hi) hst (fun x hx => hd x (ho hx))
    (h₁.add h₄) ?_).trans ?_
  · have hl := ae_mono (Measure.restrict_mono_set volume hsub)
    filter_upwards [he.filter_mono hl,h₀.filter_mono hl,ae_restrict_mem measurableSet_Ioc]
      with x hx hy' hx'
    refine hx.trans ?_
    rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM x (Ioc_subset_Icc_self hx'))
      (by positivity)) le_rfl
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₄,integral_mul_const,integral_const_mul,← add_assoc,
    accumulated_sub hy hs hst ht]
  refine add_le_add le_rfl ?_
  have hnn : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ r * Y x * (1/4)^r + P x := by
    filter_upwards [h₀] with x hx
    exact add_nonneg (by positivity) (hp₀ x)
  refine (setIntegral_mono_set h₃ hnn (Eventually.of_forall hsub)).trans_eq ?_
  rw [integral_add h₂ hp,integral_mul_const,integral_const_mul,add_comm]
  rfl

end FengWangKac.Boltzmann.Continuation.Fluctuation
