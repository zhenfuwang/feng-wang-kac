import FengWangKac.SharpLowerRowApprox

/-! # Extending short-time one-label control by the sharp marginal distance bound -/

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

theorem gap_sup (h : EntropyPair F G) (hx : Test X) (hy : Test Y)
    (hb : ∀ V, |X V - Y V| ≤ B) :
    |gap F G X - gap F G Y| ≤ (∫ V, |F V - G V|) * B := by
  have hi := h.integrable_left.sub' h.integrable_right
  rw [← gap_test_sub h hx hy,gap,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hx.sub hy).integrable_mul hi).abs (hi.abs.mul_const _) ?_)
  intro V
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem Control.row_sup (h : Control l L D p M J u) (s : Sample u) (hx : Test φ) (hy : Test ψ)
    (hb : ∀ v, |φ v - ψ v| ≤ B) :
    |s.rowError φ - s.rowError ψ| ≤ √(2*D) * B := by
  have hr := (h.bounds s).rate
  have hd := hr.distance zero_lt_one s.pos
  have hB := (abs_nonneg _).trans (hb 0)
  have he := gap_sup (hr.pair zero_lt_one s.pos)
    (hx.comp (measurable_pi_apply (0 : Fin 1))) (hy.comp (measurable_pi_apply (0 : Fin 1)))
    (fun V => hb (V 0))
  have hn := s.cast_pos
  have h₁ : (s.n:ℝ) * |oneGap s.pos s.density s.ref φ - oneGap s.pos s.density s.ref ψ| ≤
      √(2*D) * B := by
    refine (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hd hB)) hn.le).trans_eq ?_
    rw [Nat.cast_one]
    field_simp
  rw [Sample.rowError,Sample.rowError,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.cast_one)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (abs_nonneg _)).trans h₁

def SmoothRows (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ φ : Velocity → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun s => s.rowError φ) (origin u) (𝓝 0)

theorem compact_test (hc : Continuous φ) (hk : HasCompactSupport φ) : Test φ :=
  ⟨hc.measurable,by simpa only [Real.norm_eq_abs] using hk.exists_bound_of_continuous hc⟩

theorem Control.compact_rows (h : Control l L D p M J u) (hs : SmoothRows u)
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun s => s.rowError φ) (origin u) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd := h.window.coeff
  have hp : 0 < √(2*D) := by positivity
  obtain ⟨ψ,hd',hk',he⟩ := compact_approx hc hk (show 0 < ε/2 / √(2*D) by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hs ψ hd' hk') (ε/2) (by positivity)] with s hw
  have hb := h.row_sup s (compact_test hc hk) (compact_test hd'.continuous hk') he
  rw [mul_div_cancel₀ _ hp.ne'] at hb
  rw [Real.dist_eq] at hw ⊢
  linarith only [hw,hb,abs_sub_le (s.rowError φ) (s.rowError ψ) 0]

theorem Control.rows (h : Control l L D p M J u) (hf : PositiveDensity (u 0))
    (hs : SmoothRows u) (hk : Test K) (hc : Continuous K) (ht : HasCompactSupport K) :
    Tendsto (fun s => s.rowError (rowMean (h.measure s : Measure Velocity) K)) (origin u) (𝓝 0) := by
  let μ := (hf.law : Measure Velocity)
  obtain ⟨B,hB⟩ := hk.bound
  have h₁ := h.compact_rows hs (row_continuous μ hk hc) (row_compact μ ht)
  have h₂ := ((h.l1 hf).const_mul B).const_mul (√(2*D))
  rw [mul_zero,mul_zero] at h₂
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ hε',h₂.eventually (gt_mem_nhds hε')] with s hw hv
  let ν := (h.measure s : Measure Velocity)
  have hb := h.row_sup s (hk.int ν) (hk.int μ) (h.row_difference hf hk hB s)
  rw [Real.dist_eq] at hw ⊢
  exact (abs_sub_le _ (s.rowError (rowMean μ K)) _).trans_lt
    ((add_lt_add (hb.trans_lt hv) hw).trans_eq (add_halves ε))

theorem Control.source (h : Control l L D p M J u) (hf : PositiveDensity (u 0))
    (hs : SmoothRows u) (hk : Kernel C K) :
    Tendsto (fun s => s.error K) (origin u) (𝓝 0) := by
  apply h.remove hk
  intro H hH hsym hc ht
  have he := (h.centered hH hsym).add ((h.rows hf hs hH hc ht).const_mul 2)
  rw [mul_zero,add_zero] at he
  exact he.congr' (Eventually.of_forall fun s => (h.decompose s hH).symm)

end FengWangKac.Sharp.Lower
