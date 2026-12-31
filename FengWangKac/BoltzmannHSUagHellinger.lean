import FengWangKac.BoltzmannHSUagVelocity

/-! # Square-integrable time speed in Hellinger distance -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

def timeAction (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) :=
  ∫ z, timeScore b γ u z ∂(volume.restrict (Ioc s t)).prod volume

theorem score_interval (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Integrable (timeScore b γ u) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨_,_,he⟩ := temporal_fisher S (show 0 < t+1 by linarith)
  have hi := (he H).integrable
  unfold window at hi
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi
  rw [Measure.restrict_prod_eq_prod_univ] at hi ⊢
  exact hi.mono_measure (Measure.restrict_mono (Set.prod_mono
    (Ioc_subset_Ioc hs (by linarith : t ≤ t+1)) Subset.rfl) le_rfl)

theorem timeAction_nonneg (H : S.Limit φ u) (hs : 0 ≤ s) (t : ℝ) :
    0 ≤ timeAction b γ u s t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  exact timeScore_nonneg H (hs.trans hz.1.le) _

theorem rootSpeed_square (H : S.Limit φ u) (ht : 0 ≤ t) (v : Velocity) :
    rootSpeed b γ u t v ^ 2 = 1/4 * timeScore b γ u (t,v) := by
  have hn := (H.density t ht).nonneg v
  simp only [rootSpeed,timeScore,div_pow,mul_pow,amplitude,Real.sq_sqrt hn]
  ring

theorem rootSpeed_int (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Expected ((volume.restrict (Ioc s t)).prod volume)
      (fun z => rootSpeed b γ u z.1 z.2 ^ 2) (1/4 * timeAction b γ u s t) := by
  have he : Expected ((volume.restrict (Ioc s t)).prod volume)
      (timeScore b γ u) (timeAction b γ u s t) := ⟨score_interval H hs ht,le_rfl⟩
  have hh := he.scale (by norm_num : (0:ℝ) ≤ 1/4)
  have hr : (fun z => rootSpeed b γ u z.1 z.2 ^ 2)
      =ᵐ[(volume.restrict (Ioc s t)).prod volume] (fun z => 1/4 * timeScore b γ u z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact rootSpeed_square H (hs.trans hz.1.le) _
  exact ⟨hh.integrable.congr hr.symm,(integral_congr_ae hr).trans_le hh.le⟩

theorem square_average (hst : s ≤ t) (hi : IntegrableOn (fun x => H x ^ 2) (Ioc s t)) :
    (∫ x in Ioc s t, H x)^2 ≤ (t-s) * ∫ x in Ioc s t, H x ^ 2 := by
  rcases hst.eq_or_lt with h|h
  · subst t
    simp
  by_cases hh : IntegrableOn H (Ioc s t)
  · let m := ∫ x in Ioc s t, H x
    let d := m / (t-s)
    have h₁ : IntegrableOn (fun _ => d^2) (Ioc s t) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have h₂ := hh.const_mul (2*d)
    have he := integral_mono h₂ (hi.add h₁) (fun x => show 2*d*H x ≤ H x^2+d^2 by
      linarith only [sq_nonneg (H x-d)])
    rw [integral_const_mul,integral_add' hi h₁,setIntegral_const,Real.volume_real_Ioc_of_le hst,
      smul_eq_mul] at he
    have hp := sub_pos.mpr h
    have hk : (t-s)*d = m := by unfold d; field_simp
    change 2*d*m ≤ _ at he
    change m^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_left he hp.le,congrArg (fun a => a^2) hk,
      congrArg (fun a => a*m) hk]
  rw [integral_undef hh,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg (sub_nonneg.mpr hst) (integral_nonneg fun _ => sq_nonneg _)

theorem hellinger (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Expected volume (fun v => (amplitude (u t) v - amplitude (u s) v)^2)
      ((t-s)/4 * timeAction b γ u s t) := by
  have hi := rootSpeed_int H hs ht
  have hh := hi.integrable.integral_prod_right
  have he : Expected volume (fun v => ∫ r in Ioc s t, rootSpeed b γ u r v ^ 2)
      (1/4 * timeAction b γ u s t) :=
    ⟨hh,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩
  have hm (x) (hx : 0 ≤ x) : Measurable (amplitude (u x)) :=
    Real.continuous_sqrt.measurable.comp (H.density x hx).measurable
  refine ((he.scale (sub_nonneg.mpr ht)).trans (by exact le_of_eq (by ring))).mono_ae
    (((hm t (hs.trans ht)).sub (hm s hs)).pow_const _) (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [sections H hs ht,hi.integrable.prod_left_ae] with v hv hv'
  rw [hv.sqrt]
  exact square_average ht hv'

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
