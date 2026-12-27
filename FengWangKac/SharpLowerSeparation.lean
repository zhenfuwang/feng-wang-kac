import FengWangKac.SharpLowerShortTime

/-!
# Detecting a first-order correction with a moving quadratic moment

A single positive time and a single particle threshold work simultaneously
for every marginal and every weak particle solution.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

theorem integral_lower {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1)) (hz : g 0 ≠ 0) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, t ≤ δ →
      2 * (|g 0| / 4) * t ≤ |∫ r in Ioc 0 t, g r| := by
  have hp := abs_pos.mpr hz
  obtain ⟨η,hη,h⟩ := (Metric.continuousWithinAt_iff.mp
    (hc 0 ⟨le_rfl,zero_le_one⟩)) (|g 0|/2) (by positivity)
  refine ⟨η/2,by positivity,fun t ht ht' => ?_⟩
  have hi : IntegrableOn g (Ioc 0 t) := hc.integrableOn_Icc.mono_set
    (fun _ hr => ⟨hr.1.le,hr.2.trans ht.2⟩)
  have he : |∫ r in Ioc 0 t, g r - g 0| ≤ |g 0|/2 * t := by
    refine integral_bound ht.1 (fun r hr => ?_)
    have hd : dist r 0 < η := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
      linarith only [hr.2,ht',hη]
    simpa only [Real.dist_eq] using (h ⟨hr.1.le,hr.2.trans ht.2⟩ hd).le
  rw [integral_sub hi (integrableOn_const measure_Ioc_lt_top.ne),
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul] at he
  have hu := abs_sub_le (t * g 0) (∫ r in Ioc 0 t, g r) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_nonneg ht.1] at hu
  linarith only [hu,he]

theorem Control.separation (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible (quad A)) (hz : referenceSource u (weakKernel (quad A)) 0 ≠ 0)
    (hT : 0 < T) : ∃ t ∈ Ioc 0 T, t ≤ 1 ∧ Separation A u t := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨η,hη,hl⟩ := integral_lower (h.source_continuous hi hk.test) hz
  let a := |referenceSource u (weakKernel (quad A)) 0| / 4
  have hp : 0 < a := div_pos (abs_pos.mpr hz) (by norm_num)
  obtain ⟨m,δ,hδ,he⟩ := h.short_time hi ha hp
  let t := min (min δ η) (min T 1)
  have ht : 0 < t := lt_min (lt_min hδ hη) (lt_min hT zero_lt_one)
  have h₁ : t ≤ min δ η := min_le_left _ _
  have h₂ : t ≤ min T 1 := min_le_right _ _
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,h₂.trans (min_le_right _ _)⟩
  have hh : 2*a*t ≤ |sigma A (u t) - sigma A (u 0)| := by
    change 2*a*t ≤ |mean (u t) (quad A) - mean (u 0) (quad A)|
    rw [h.continuum hi ha ht']
    exact hl t ht' (h₁.trans (min_le_right _ _))
  refine ⟨t,⟨ht,h₂.trans (min_le_left _ _)⟩,ht'.2,?_,a*t,mul_pos hp ht,?_⟩
  · exact Ne.symm (sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) hh)))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2] with n hn hn'
  intro P hP h₀ i
  let s : Sample u := ⟨n,hn',t,ht',P,hP,h₀⟩
  have hb : |(n:ℝ)*(cov A (P t) i i - sigma A (u t)) +
      (sigma A (u t) - sigma A (u 0))| ≤ a*t := he s hn (h₁.trans (min_le_left _ _)) i
  let x := (n:ℝ)*(cov A (P t) i i - sigma A (u t))
  let y := sigma A (u t) - sigma A (u 0)
  have hxy : |y| ≤ |x+y| + |x| := by
    simpa only [add_sub_cancel_left] using abs_sub (x+y) x
  have h₃ : a*t ≤ |x| := by linarith only [hxy,hb,hh]
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr s.pos
  rw [div_le_iff₀ hn₁,mul_comm _ (n:ℝ),← abs_of_pos hn₁,← abs_mul]
  exact h₃

theorem Control.sharpness (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible (quad A)) (hz : referenceSource u (weakKernel (quad A)) 0 ≠ 0)
    (hT : 0 < T) : ∃ t ∈ Ioc 0 T, SharpAt u t := by
  obtain ⟨t,ht,ht',hs⟩ := h.separation hi ha hz hT
  exact ⟨t,ht,h.window.sharp ⟨ht.1.le,ht'⟩ hs⟩

end FengWangKac.Sharp.Lower
