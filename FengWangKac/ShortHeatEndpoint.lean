import FengWangKac.ShortHeatEndpointFubini
import FengWangKac.ShortHeatEndpointScale
import FengWangKac.ShortLogControl

/-!
# Endpoint conversion for heat-regularized logarithmic tests

Move the heat operator to the logarithm, whose quadratic growth is
uniform on each bounded time interval. The fixed Gaussian representation
then converges by joint continuity, including at the initial time.
No continuity of the density being tested is required.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.ShortLog

open ShortHeat

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}
  {t α T : ℝ} {g : Velocity → ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
  {s : ℝ → ℝ}

theorem log_continuous (h : LocalLandauInputs a u) (ht : 0 ≤ t) :
    Continuous (logDensity (u t)) :=
  (h.continuous t ht).log fun x => (h.pos t ht x).ne'

theorem pairing_eq (h : LocalLandauInputs a u) (hα : 0 < α)
    (hg : Admissible α g) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) :
    pairing (u t) g r = ∫ v, flow (logDensity (u t)) r v * g v := by
  obtain ⟨_,_,hl,_⟩ := growth h (show 0 < t+1 by linarith)
  exact (flow_mul hα hg hr (log_continuous h ht).measurable (hl t ht (by linarith))).2.2

theorem log_flow_limit (h : LocalLandauInputs a u) (ht : 0 ≤ t)
    (hr : Tendsto (fun r => r) l (𝓝 t)) (hr' : ∀ᶠ r in l, 0 ≤ r)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ r in l, 0 < s r) (x : Velocity) :
    Tendsto (fun r => flow (logDensity (u r)) (s r) x) l (𝓝 (logDensity (u t) x)) := by
  obtain ⟨M,hM,hl,_⟩ := growth h (show 0 < t+1 by linarith)
  have he : Tendsto (fun r => scaled (logDensity (u r)) (s r) x) l
      (𝓝 (scaled (logDensity (u t)) 0 x)) := by
    unfold scaled
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => 2*M*bracket x ^ 2 * heatMoment z) ?_ ?_
      (heatMoment_integrable.const_mul _) ?_
    · filter_upwards [hr'] with r hr₀
      exact ((kernel_continuous 1).mul ((log_continuous h hr₀).comp
        (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable
    · filter_upwards [hr',hr.eventually (gt_mem_nhds (lt_add_one t)),hs',
        hs.eventually (gt_mem_nhds zero_lt_one)] with r hr₀ hr₁ hs₀ hs₁
      exact ae_of_all _ (heatMoment_bound hM.le (hl r hr₀ hr₁.le) ⟨hs₀.le,hs₁.le⟩ x)
    · filter_upwards with z
      have hz : Tendsto (fun r => x - √(s r) • z) l (𝓝 (x - √(0:ℝ) • z)) :=
        tendsto_const_nhds.sub (hs.sqrt.smul tendsto_const_nhds)
      have hv : Tendsto (fun r => (r,x - √(s r) • z)) l
          (𝓝[Ici 0 ×ˢ (univ : Set Velocity)] (t,x - √(0:ℝ) • z)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds hz, hr'.mono fun _ hr₀ => ⟨hr₀,mem_univ _⟩⟩
      have hu := (h.classical.choose_spec.continuous (t,x - √(0:ℝ) • z) ⟨ht,mem_univ _⟩).tendsto.comp hv
      exact tendsto_const_nhds.mul (hu.log (h.pos t ht _).ne')
  rw [scaled_zero] at he
  exact he.congr' (hs'.mono fun _ h' => (flow_scaled _ h' x).symm)

/-- Both endpoints are instances of the same two-parameter limit. -/
theorem pairing_limit (h : LocalLandauInputs a u) (hα : 0 < α) (hg : Admissible α g)
    (ht : 0 ≤ t) (hr : Tendsto (fun r => r) l (𝓝 t)) (hr' : ∀ᶠ r in l, 0 ≤ r)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ r in l, 0 < s r) :
    Tendsto (fun r => pairing (u r) g (s r)) l (𝓝 (∫ v, logDensity (u t) v * g v)) := by
  obtain ⟨M,hM,hl,_⟩ := growth h (show 0 < t+1 by linarith)
  have hb : ∀ᶠ r in l, r ∈ Icc 0 (t+1) ∧ s r ∈ Ioc 0 1 := by
    filter_upwards [hr',hr.eventually (gt_mem_nhds (lt_add_one t)),hs',
      hs.eventually (gt_mem_nhds zero_lt_one)] with r hr₀ hr₁ hs₀ hs₁
    exact ⟨⟨hr₀,hr₁.le⟩,⟨hs₀,hs₁.le⟩⟩
  let D := fun x => 2 * M * bracket x ^ 2 * (∫ z, heatMoment z)
  have hd : Integrable (fun x => D x * exp (-α * ‖x‖^2)) := by
    refine (MomentGrowth.gaussian_power 2 (2*M*(∫ z, heatMoment z)) hα).congr ?_
    filter_upwards with x
    unfold D
    ring
  have he : Tendsto (fun r => ∫ x, flow (logDensity (u r)) (s r) x * g x) l
      (𝓝 (∫ x, logDensity (u t) x * g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hd ?_
    · filter_upwards [hb] with r hr₀
      exact (flow_mul hα hg hr₀.2.1 (log_continuous h hr₀.1.1).measurable
        (hl r hr₀.1.1 hr₀.1.2)).2.1.aestronglyMeasurable
    · filter_upwards [hb] with r hr₀
      filter_upwards [hg.bounds] with x hx
      rw [norm_mul,Real.norm_of_nonneg hx.1,flow_scaled _ hr₀.2.1]
      have hD : ‖scaled (logDensity (u r)) (s r) x‖ ≤ D x :=
        scaled_bound hM.le (hl r hr₀.1.1 hr₀.1.2) ⟨hr₀.2.1.le,hr₀.2.2⟩ x
      exact mul_le_mul hD hx.2 hx.1 ((norm_nonneg _).trans hD)
    · exact ae_of_all _ fun x => (log_flow_limit h ht hr hr' hs hs' x).mul tendsto_const_nhds
  exact he.congr' (hb.mono fun r hr₀ => (pairing_eq h hα hg hr₀.1.1 hr₀.2.1).symm)

theorem pairing_initial (h : LocalLandauInputs a u) (hα : 0 < α) (hg : Admissible α g) :
    Tendsto (fun r => pairing (u r) g r) (𝓝[>] 0)
      (𝓝 (∫ v, logDensity (u 0) v * g v)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact pairing_limit h hα hg le_rfl hr (hp.mono fun _ h' => h'.le) hr hp

theorem pairing_terminal (h : LocalLandauInputs a u) (hα : 0 < α) (hg : Admissible α g)
    (hT : 0 < T) :
    Tendsto (fun r => pairing (u r) g (T-r)) (𝓝[<] T)
      (𝓝 (∫ v, logDensity (u T) v * g v)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun r => T-r) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using hr.const_sub T
  have hp : ∀ᶠ r in 𝓝[<] T, r < T := self_mem_nhdsWithin
  exact pairing_limit h hα hg hT.le hr ((hr.eventually (lt_mem_nhds hT)).mono
    (fun _ h' => h'.le)) hs (hp.mono fun _ h' => sub_pos.mpr h')

/-- On the backward segment the parameter is the heat scale itself. -/
theorem pairing_backward (h : LocalLandauInputs a u) (hα : 0 < α) (hg : Admissible α g)
    (hT : 0 < T) :
    Tendsto (fun r => pairing (u (T-r)) g r) (𝓝[>] 0)
      (𝓝 (∫ v, logDensity (u T) v * g v)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hs : Tendsto (fun r => T-r) (𝓝[>] 0) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp.mono fun _ h' => sub_lt_self _ h'⟩
    simpa only [sub_zero] using hr.const_sub T
  simpa only [Function.comp_def, sub_sub_cancel] using (pairing_terminal h hα hg hT).comp hs

end FengWangKac.ShortLog
