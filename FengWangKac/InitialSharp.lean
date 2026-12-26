import FengWangKac.InitialSharpHessian
import FengWangKac.InitialSharpDifference
import FengWangKac.LandauUpperTrace

/-!
# A normalized Hessian trace from sharp directional bounds

The strict gap of one in the normalized initial bound absorbs the
directional error and the change of density. Compactness gives a
single positive interval and a single error tolerance for every
point of the chosen ball.
-/

noncomputable section
open Set Real Metric
open scoped ContDiff

namespace FengWangKac.InitialSharp

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

private theorem tolerance (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (R : ℝ) :
    ∃ ε > (0:ℝ), ∀ t, 0 < t → t ≤ ε → ∀ v, ‖v‖ ≤ R →
      3 * ((a.L₂+a.L₁^2) * bracket v ^ 2 * u 0 v + ε)^2 <
        initialRatioBound a * bracket v ^ 4 * (u t v)^2 := by
  let F := fun z : (ℝ × ℝ) × Velocity =>
    3 * ((a.L₂+a.L₁^2) * bracket z.2 ^ 2 * u 0 z.2 + z.1.2)^2
  let G := fun z : (ℝ × ℝ) × Velocity =>
    initialRatioBound a * bracket z.2 ^ 4 * (u (max z.1.1 0) z.2)^2
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hf : Continuous F := by
    have hc := hi.continuous
    unfold F
    fun_prop
  have hg : Continuous G := by
    have hm : Continuous (fun z : (ℝ × ℝ) × Velocity => (max z.1.1 0,z.2)) := by fun_prop
    have hc : Continuous (fun z : (ℝ × ℝ) × Velocity => u (max z.1.1 0) z.2) :=
      h.continuous.comp_continuous hm fun z => ⟨le_max_right z.1.1 (0:ℝ),mem_univ _⟩
    exact (continuous_const.mul ((hb.comp continuous_snd).pow 4)).mul (hc.pow 2)
  have he : ({(0,0)} : Set (ℝ × ℝ)) ×ˢ closedBall (0 : Velocity) R ⊆ {z | F z < G z} := by
    rintro ⟨s,v⟩ ⟨hs,_⟩
    change s = (0,0) at hs
    subst s
    simp only [mem_setOf,F,G,max_self,add_zero,initialRatioBound]
    have hp := hi.pos v
    have hv := bracket_pos v
    linarith only [show 0 < bracket v^4 * u 0 v ^ 2 by positivity]
  obtain ⟨U,V,hU,_,h₀,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_lt hf hg) he
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨r/2,by positivity,?_⟩
  intro t ht ht' v hR
  have htU : (t,r/2) ∈ U := hrU (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,dist_zero_right,
      Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (half_pos hr).le]
    constructor <;> linarith)
  have hV : v ∈ V := hv (by simpa only [mem_closedBall,dist_zero_right] using hR)
  have hh : F ((t,r/2),v) < G ((t,r/2),v) :=
    hUV (show ((t,r/2),v) ∈ U ×ˢ V from ⟨htU,hV⟩)
  simpa only [F,G,max_eq_left ht.le] using hh

theorem trace (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hd : ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ →
      ∀ v, ‖v‖ ≤ R → ∀ p : Velocity, ‖p‖ = 1 → |directionalSecond (u t) v p| ≤
        (a.L₂+a.L₁^2) * bracket v ^ 2 * u 0 v + ε) :
    HessianRatioTrace u (initialRatioBound a) := by
  intro R
  obtain ⟨ε,hε,he⟩ := tolerance h hi R
  obtain ⟨δ,hδ,hd'⟩ := hd (max 1 R) (zero_lt_one.trans_le (le_max_left _ _)) ε hε
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro t ht ht' v hv
  have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hs ht
  have hh := hessian_square_bound hf v
    (hd' t ht (ht'.trans (min_le_left _ _)) v (hv.trans (le_max_right _ _)))
  have hb := hh.trans_lt (he t ht (ht'.trans (min_le_right _ _)) v hv)
  have hp := h.nonneg t ht.le v
  have hpos : 0 < u t v := lt_of_le_of_ne hp fun hz => by
    rw [← hz,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero] at hb
    exact (Higher.hessian_nonneg _ _).not_gt hb
  have hbr := bracket_pos v
  rw [div_le_iff₀ (by positivity),hessianRatio,div_le_iff₀ (by positivity)]
  exact hb.le

end FengWangKac.InitialSharp
