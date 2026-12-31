import FengWangKac.BoltzmannHSUagCalculus

/-! # A common positive time primitive at almost every velocity -/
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

def path (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ)
    (r : ℝ) (v : Velocity) :=
  (∫ τ in Ioc s r, flux b γ (u τ) v) + u s v

theorem path_meas (H : S.Limit φ u) (hs : 0 ≤ s) :
    Measurable (Function.uncurry (path b γ u s)) := by
  let Y (z : (ℝ × Velocity) × ℝ) := flux b γ (u z.2) z.1.2
  let A : Set ((ℝ × Velocity) × ℝ) := {z | z.2 ∈ Ioc s z.1.1}
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hy : Measurable Y :=
    (flux_joint b γ H.joint).comp (measurable_snd.prodMk measurable_fst.snd)
  have hm := ((hy.indicator ha).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he (z : ℝ × Velocity) : (∫ r, A.indicator Y (z,r)) =
      ∫ r in Ioc s z.1, flux b γ (u r) z.2 := by
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he] at hm
  exact hm.add ((H.density s hs).measurable.comp measurable_snd)

theorem path_eq (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    path b γ u s t =ᵐ[volume] u t := by
  filter_upwards [StrongLimit.mild_sub H hs ht] with v hv
  exact (sub_eq_iff_eq_add.mp hv).symm

theorem path_integral (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ v : Velocity, Primitive (fun r => path b γ u s r v)
      (fun r => flux b γ (u r) v) s t := by
  filter_upwards [(StrongLimit.subinterval H hs ht).prod_left_ae] with v hv
  have hi : IntervalIntegrable (fun r => flux b γ (u r) v) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hv
  have he := (primitive_integral hi ht).add_const (u s v)
  have hh : EqOn (fun r => path b γ u s r v)
      (fun r => (∫ r' in s..r, flux b γ (u r') v) + u s v) (Icc s t) := by
    intro r hr
    dsimp only
    rw [path,intervalIntegral.integral_of_le hr.1]
  refine ⟨ht,hi,he.continuous.congr hh,fun a b ha hab hb => ?_⟩
  have h₁ := hh (show b ∈ Icc s t from ⟨ha.trans hab,hb⟩)
  have h₂ := hh (show a ∈ Icc s t from ⟨ha,hab.trans hb⟩)
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  exact he.change _ _ ha hab hb

theorem flip_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (hm : MeasurableSet {z | P z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P (x,y)) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x,y) := by
  have he := (Measure.ae_prod_iff_ae_ae hm).mpr h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

theorem continuous_lower (hc : ContinuousOn H (Icc s t)) (hs : c ≤ H s)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc s t), c ≤ H r) : ∀ r ∈ Icc s t, c ≤ H r := by
  intro r hr
  rcases hr.1.eq_or_lt with h|h
  · rwa [← h]
  by_contra! hh
  obtain ⟨z,hz,hz'⟩ := shrink_left (show r ∈ Ioc s t from ⟨h,hr.2⟩)
    ((hc r hr).tendsto.eventually (gt_mem_nhds hh))
  have h₁ := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hz.1 hr.2) hl
  have h₂ : (volume : Measure ℝ) (Ioc z r) ≠ 0 :=
    Real.volume_Ioc.trans_ne (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hz.2))
  haveI : NeZero ((volume : Measure ℝ).restrict (Ioc z r)) :=
    ⟨mt Measure.restrict_eq_zero.mp h₂⟩
  obtain ⟨x,hx,hx'⟩ := (h₁.and (ae_restrict_mem measurableSet_Ioc)).exists
  exact (hz' _ (Ioc_subset_Icc_self hx')).not_ge hx

structure Section (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ)
    (v : Velocity) : Prop where
  integral : Primitive (fun r => path b γ u s r v) (fun r => flux b γ (u r) v) s t
  positive : ∀ r ∈ Icc s t, 0 < path b γ u s r v
  ae : ∀ᵐ r ∂volume.restrict (Ioc s t), path b γ u s r v = u r v
  left : path b γ u s s v = u s v
  right : path b γ u s t v = u t v

theorem sections (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ v ∂volume, Section b γ u s t v := by
  obtain ⟨c,hc,A,_,hl⟩ := Partial.scheme_floor S (hs.trans ht)
  have he : ∀ᵐ v : Velocity ∂volume, ∀ᵐ r ∂volume.restrict (Ioc s t),
      path b γ u s r v = u r v := by
    refine flip_ae (P := fun z => path b γ u s z.1 z.2 = u z.1 z.2)
      (measurableSet_eq_fun (path_meas H hs) H.joint) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact path_eq H hs hr.1.le
  have h₀ (r : ℝ) (hr : r ∈ Icc s t) : ∀ᵐ v : Velocity ∂volume, bell c A v ≤ u r v := by
    have hx : r ∈ Icc (0:ℝ) t := ⟨hs.trans hr.1,hr.2⟩
    filter_upwards [H.pointwise r hx.1] with v hv
    exact ge_of_tendsto hv (Eventually.of_forall fun n => hl (φ n) _ hx v)
  have h₁ : ∀ᵐ v : Velocity ∂volume, ∀ᵐ r ∂volume.restrict (Ioc s t), bell c A v ≤ u r v := by
    have hm : Measurable (bell c A) := (show Continuous (bell c A) by unfold bell; fun_prop).measurable
    refine flip_ae (P := fun z => bell c A z.2 ≤ u z.1 z.2)
      (measurableSet_le (hm.comp measurable_snd) H.joint) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h₀ r (Ioc_subset_Icc_self hr)
  filter_upwards [path_integral H hs ht,path_eq H hs ht,path_eq H hs le_rfl,
    h₀ _ (left_mem_Icc.mpr ht),he,h₁] with v hi hv hv' hs' he' hl'
  refine ⟨hi,?_,he',hv',hv⟩
  have h₃ : ∀ᵐ r ∂volume.restrict (Ioc s t), bell c A v ≤ path b γ u s r v := by
    filter_upwards [he',hl'] with r hr hg
    exact hg.trans_eq hr.symm
  exact fun r hr => (mul_pos hc (exp_pos _)).trans_le
    (continuous_lower hi.continuous (hs'.trans_eq hv'.symm) h₃ r hr)

def rootSpeed (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (r : ℝ) (v : Velocity) :=
  flux b γ (u r) v / (2*amplitude (u r) v)

def score (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  flux b γ f v / f v

theorem Section.sqrt (h : Section b γ u s t v) :
    amplitude (u t) v - amplitude (u s) v =
      ∫ r in Ioc s t, rootSpeed b γ u r v := by
  have he := (h.integral.sqrt h.positive).integral
  rw [h.left,h.right,intervalIntegral.integral_of_le h.integral.ordered] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [h.ae] with r hr
  rw [hr]
  rfl

theorem Section.log (h : Section b γ u s t v) :
    logDensity (u t) v - logDensity (u s) v =
      ∫ r in Ioc s t, score b γ (u r) v := by
  have he := (h.integral.log h.positive).integral
  rw [h.left,h.right,intervalIntegral.integral_of_le h.integral.ordered] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [h.ae] with r hr
  rw [hr]
  rfl

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
