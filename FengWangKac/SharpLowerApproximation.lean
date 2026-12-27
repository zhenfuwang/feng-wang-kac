import FengWangKac.SharpLowerOrigin

/-! # Removing a singular truncation uniformly at the scale of the first correction -/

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

theorem approximation_limit {α : Type*} {q : Filter α} {g : α → ℝ}
    {g' : ℕ → α → ℝ} (h : ∀ m, Tendsto (g' m) q (𝓝 0))
    (he : ∀ ε > (0:ℝ), ∃ m : ℕ, ∀ x, |g x - g' m x| < ε) :
    Tendsto g q (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := he (ε/2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h m) (ε/2) (by positivity)] with x hx
  rw [Real.dist_eq] at hx ⊢
  linarith only [abs_sub_le (g x) (g' m x) 0,hm x,hx]

theorem small_weights {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (D B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∃ m : ℕ, 4*D * (a * B + likelihoodCost a * v m) < ε^2 := by
  have hh : Tendsto (fun a : ℝ => 4*D * (a * B)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const B).const_mul (4*D)
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_nhdsWithin.and
    (hh.eventually (gt_mem_nhds (pow_pos hε 2))))).exists
  have ht := ((hv.const_mul (likelihoodCost a)).const_add (a * B)).const_mul (4 * D)
  rw [mul_zero,add_zero] at ht
  exact ⟨a,ha,(ht.eventually (gt_mem_nhds ha')).exists⟩

theorem majorant_limit (hw : Majorant l L Y₂) {R : ℕ → Velocity × Velocity → ℝ}
    (hb : ∀ m, SingularTest C (R m)) (ht : ∀ z, Tendsto (fun m => R m z) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ V, Y₂ V * two (R m) V ^ 2) atTop (𝓝 0) := by
  let W := fun V => C^2 * (Y₂ V * singular V^2)
  have hp (V) := (hw.positive V).le
  have hh : Tendsto (fun m => ∫ V, Y₂ V * two (R m) V ^ 2) atTop
      (𝓝 (∫ _ : Configuration 2, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence W (fun m =>
      ((hb m).square (ae_of_all _ hp) hw.integrable hw.square).1.aestronglyMeasurable)
        (hw.square.const_mul _) (fun m => ?_) ?_
    · filter_upwards with V
      rw [Real.norm_of_nonneg (mul_nonneg (hp V) (sq_nonneg _))]
      have he := pow_le_pow_left₀ (abs_nonneg _) ((hb m).2 (V 0) (V 1)) 2
      rw [sq_abs,mul_pow] at he
      exact (mul_le_mul_of_nonneg_left he (hp V)).trans_eq (by unfold W singular; ring)
    · filter_upwards with V
      simpa only [two,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        ((ht (V 0,V 1)).pow 2).const_mul (Y₂ V)
  rwa [integral_zero] at hh

theorem Control.small_test (h : Control l L D p M J u) {R : ℕ → Velocity × Velocity → ℝ}
    (hb : ∀ m, SingularTest C (R m)) (ht : ∀ z, Tendsto (fun m => R m z) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ s : Sample u, |s.error (R m)| < ε := by
  obtain ⟨W,hw⟩ := majorant h.window.lower h.window.upper
  have hv := majorant_limit hw hb ht
  obtain ⟨a,ha,m,hm⟩ := small_weights hv D (C^2 * J) hε
  refine ⟨m,fun s => ?_⟩
  have he := ((h.bounds s).comparison s.size (h.hardy s) hw ha (hb m)).trans_lt hm
  have hn := s.cast_one
  have he' := lt_of_pow_lt_pow_left₀ 2 hε.le ((sq_abs _).trans_lt he)
  rw [abs_mul,abs_of_pos s.cast_pos] at he'
  rw [Sample.error,abs_mul,abs_of_nonneg (sub_nonneg.mpr hn)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (abs_nonneg _)) he'

end FengWangKac.Sharp.Lower
