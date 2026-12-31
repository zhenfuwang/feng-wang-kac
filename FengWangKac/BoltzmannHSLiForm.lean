import FengWangKac.BoltzmannHSLiHardy

/-! # A coercive Gaussian radial form under vanishing endpoint flux -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


/-- All radial boundary terms, in the original variable h. -/
def flux (γ ℓ c : ℝ) (h : ℝ → ℝ) (r : ℝ) :=
  operatorFlux γ ℓ c h r + expansionFlux γ (ℓ - γ ^ 2 / 4) (twist γ h) r +
    hardyFlux (twist γ h) r

theorem flux_has (hh : Smooth h) (hr : 0 < r) (γ ℓ c d : ℝ) :
    HasDerivAt (flux γ ℓ c h)
      (production γ ℓ c d h r - remainder γ (ℓ - γ ^ 2 / 4) c d (twist γ h) r) r := by
  have h₁ := operator_has hh hr γ ℓ c d
  have h₂ := expansion_has (hh.tw γ) hr γ (ℓ - γ ^ 2 / 4) c d
  have h₃ := hardy_has (hh.tw γ) hr γ (ℓ - γ ^ 2 / 4) c d
  convert (h₁.fun_add h₂).fun_add h₃ using 1
  ring

theorem production_cont (hh : Smooth h) (γ ℓ c d : ℝ) :
    ContinuousOn (production γ ℓ c d h) (Ioi 0) := by
  have h₀ := hh.cont
  have h₁ := (hh.rad ℓ).cont
  have h₂ := ((hh.rad ℓ).rad ℓ).cont
  unfold production weight
  fun_prop (disch := intro x hx; have : 0 < x := hx; positivity)

theorem lower_cont (hz : Smooth z) : ContinuousOn (lower z) (Ioi 0) := by
  have h₀ := hz.cont
  have h₁ := hz.next.cont
  unfold lower weight
  fun_prop

/-- A derivative upper bound with zero boundary limits suffices. The auxiliary
flux derivative need not have a separate integrability proof. -/
private theorem integral_of_flux {F Y : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (hF : ∀ r > 0, HasDerivAt F (Y r) r) (hle : ∀ r > 0, Y r ≤ f r)
    (h₀ : Tendsto F (𝓝[>] 0) (𝓝 0)) (htop : Tendsto F atTop (𝓝 0)) :
    0 ≤ ∫ r in Ioi 0, f r := by
  let G := fun r => (∫ t in (0 : ℝ)..r, f t) - F r
  have hI : ∀ r > 0, IntervalIntegrable f volume 0 r := fun r hr =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (hi.mono_set (fun _ hmem => hmem.1))
  have hG : ∀ r > 0, HasDerivAt G (f r - Y r) r := by
    intro r hr
    exact (intervalIntegral.integral_hasDerivAt_right (hI r hr)
      (hf.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hf.continuousAt (isOpen_Ioi.mem_nhds hr))).sub (hF r hr)
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun r hr => (hG r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hG r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hG r (interior_subset hr)).deriv]
      exact sub_nonneg.mpr (hle r (interior_subset hr))
  have hG₀ : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hJ : ContinuousWithinAt (fun r => ∫ t in (0 : ℝ)..r, f t) (Icc 0 1) 0 :=
      intervalIntegral.continuousWithinAt_primitive (by simp)
        (by simpa using hI 1 zero_lt_one)
    have hJ' : Tendsto (fun r => ∫ t in (0 : ℝ)..r, f t) (𝓝[>] 0) (𝓝 0) := by
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hJ
      refine hJ.mono_left (nhdsWithin_le_of_mem ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with t ht ht' using
        ⟨le_of_lt ht, le_of_lt ht'⟩
    simpa [G] using hJ'.sub h₀
  have hGtop : Tendsto G atTop (𝓝 (∫ t in Ioi 0, f t)) := by
    simpa [G] using (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).sub htop
  refine ge_of_tendsto hGtop ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine le_of_tendsto hG₀ ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds ht)] with s hs hs' using hm hs ht (le_of_lt hs')

/-- Coercivity for any smooth profile whose integrals and endpoint fluxes
are well controlled. Here ℓ denotes the angular eigenvalue. -/
theorem coercive_of_flux (hh : Smooth h) (hg : γ ^ 2 ∈ Icc (4 : ℝ) 9)
    (hl : 6 ≤ ℓ) (hc : 3 ≤ c) (hd : 0 ≤ d)
    (hi : IntegrableOn (production γ ℓ c d h) (Ioi 0))
    (hj : IntegrableOn (lower (twist γ h)) (Ioi 0))
    (h₀ : Tendsto (flux γ ℓ c h) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (flux γ ℓ c h) atTop (𝓝 0)) :
    (∫ r in Ioi 0, lower (twist γ h) r) ≤ ∫ r in Ioi 0, production γ ℓ c d h r := by
  have hm : 15 / 4 ≤ ℓ - γ ^ 2 / 4 := by linarith [hg.2]
  apply sub_nonneg.mp
  rw [← integral_sub hi hj]
  exact integral_of_flux ((production_cont hh γ ℓ c d).sub (lower_cont (hh.tw γ)))
    (hi.sub hj) (fun _ hr => flux_has hh hr γ ℓ c d)
    (fun _ hr => sub_le_sub_left (lower_le_remainder hg hm hc hd _ hr) _) h₀ htop

end Fisher.GaussianMode
end FengWangKac.Boltzmann
