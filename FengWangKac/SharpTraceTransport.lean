import FengWangKac.SharpTraceRenyi

/-! # Contraction at products with weak logarithmic derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

variable {F P : ℝ → Configuration n → ℝ} {r : ℝ}

theorem PowerData.deviation (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1) (hr : 1 < r)
    (hF : IsWeakKacSolution F) (hP : IsWeakKacSolution P)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0))
    (h₁ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) (ht : 0 ≤ t) :
    Integrable (deviationCost r (F t) (P t)) ∧
    (∫ V, deviationCost r (F t) (P t) V) ≤
      ∫ V : Configuration n, deviationCost r (tensorDensity (u 0))
        (tensorDensity (smooth h (u 0))) V := by
  have hf := d.profile 0 le_rfl
  have hd := (d.diff 0 le_rfl).continuous
  have hg := d.averaged_profile hh hh' 0 le_rfl
  have hs := (smooth_contDiff hd hh).continuous
  have he := d.smoothed hh hh' 1 one_pos
  have hG := (d.flux 1 one_pos).gradient_nonneg
  have hm := radialInput_deviation he.lower he.upper hf.toPositiveDensity hg hd hs
    (show 0 ≤ 2*G*h by positivity) (zero_lt_one.trans hr) (d.near_initial hc hh hh') n
  have x := WeakTransport.of_solution hF (radialInput_density d.lower d.upper hf hd n) h₀ t
  have y := WeakTransport.of_solution hP (radialInput_density he.lower he.upper hg hs n) h₁ t
  exact x.deviation_contraction y hn ht hr (ae_of_all _ (tensorDensity_pos hg.pos)) hm

theorem PowerData.initial_ratio (d : PowerData l U G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    {j : ℕ} (hj : 0 < j) (he : Even j) (hh : 0 < h) (hh' : h ≤ 1) :
    RatioMoment j (u 0) (smooth h (u 0)) (h^2) (1 + ratioConstant l U G H j ^ j) := by
  have hf := d.profile 0 le_rfl
  have hd := (d.diff 0 le_rfl).continuous
  have hg := d.averaged_profile hh hh' 0 le_rfl
  obtain ⟨_,hi,hw⟩ := d.smooth_moment hc (show 1 ≤ (j:ℝ) by exact_mod_cast hj)
    hh hh' 0 le_rfl
  have hn : 0 ≤ weightedNorm (u 0) (fun v => smooth h (u 0) v / u 0 v - 1) j :=
    Real.rpow_nonneg (integral_nonneg fun v =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le) _
  exact ratioMoment_of_bound hf.toPositiveDensity hg.toPositiveDensity hd
    (smooth_contDiff hd hh).continuous hj he (by positivity)
    hi ((le_add_of_nonneg_left hn).trans hw)

end FengWangKac.Sharp
