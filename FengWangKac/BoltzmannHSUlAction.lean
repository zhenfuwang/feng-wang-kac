import FengWangKac.BoltzmannHSUlInverse

/-! # Integrated dissipation as a monotone control of inverse peak height -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
/-- The time variable plus cumulative center dissipation. -/
def action (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  t + ∫ r in (0:ℝ)..t, Fisher.Center.diss b γ (u r)

theorem action_derivative (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (action b γ u) (1+Fisher.Center.diss b γ (u t)) (Icc 0 T) t :=
  (hasDerivWithinAt_id t (Icc 0 T)).add
    (Fisher.Center.primitive (Fisher.Center.diss_continuous hu hb hγ) ht)

theorem action_increasing (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) : StrictMonoOn (action b γ u) (Icc 0 T) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun r => 1+Fisher.Center.diss b γ (u r))
    (convex_Icc _ _)
  · exact fun _ ht => (action_derivative hu hb hγ ht).continuousWithinAt
  · exact fun _ ht => (action_derivative hu hb hγ
      (interior_subset ht)).mono interior_subset
  · exact fun _ ht => add_pos_of_pos_of_nonneg one_pos
      (Fisher.Center.diss_nonneg _ _ (hu.slice _ (interior_subset ht)).density)

theorem action_control (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : 0 < p) (hq : p < q) (hk : k ∈ Ioc (0:ℝ) 1) (hkp : k < p)
    (hX : 0 < X) (hG : 0 < G) (hd : ∀ t ∈ Icc 0 T, Drift b γ p q G X (u t))
    (hτ : τ ∈ Icc 0 T) (hT : T-τ ≤ X^(-q)) (v : Velocity) :
    k*X^(q-p)*(T-τ) ≤ (u T v)^(-p)+p*(G*(action b γ u T-action b γ u τ)) := by
  let F := action b γ u
  let H := fun t => k*X^(q-p)*(t-τ) - p*(G*|F t-F τ|)
  have hF : ContinuousOn F (Icc 0 T) :=
    fun _ ht => (action_derivative hu hb hγ ht).continuousWithinAt
  have hJ : StrictMonoOn F (Icc 0 T) := action_increasing hu hb hγ
  have hc : ContinuousOn H (Icc 0 T) := by
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      (continuousOn_const.mul (continuousOn_const.mul (hF.sub continuousOn_const).abs))
  have hk' := hk.1
  have hh (t) : H t ≤ k*X^(q-p)*(t-τ) := sub_le_self _ (by positivity)
  have hi : H 0 ≤ 0 := (hh _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hτ.1))
  have hm (t) (ht : t ∈ Icc 0 T) : H t ≤ X^(-p) := by
    refine (hh t).trans ((mul_le_mul_of_nonneg_left
      ((sub_le_sub_right ht.2 τ).trans hT) (by positivity)).trans ?_)
    rw [mul_assoc,← Real.rpow_add hX,show q-p+ -q = -p by ring]
    exact mul_le_of_le_one_left (by positivity) hk.2
  have ht := right_mem_Icc.mpr hu.time
  have he : H T ≤ (u T v)^(-p) := by
    refine inverse_bound hu hb hγ hp hq hkp hX hc hi hm ?_ T ht v
    intro t ht' hh'
    have hl : τ < t := by
      by_contra! hz
      exact hh'.not_ge ((hh t).trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz)))
    refine ⟨_,?_,hd t ht'⟩
    have ha := ((hasDerivWithinAt_id t (Icc 0 T)).sub_const τ).const_mul (k*X^(q-p))
    rw [mul_one] at ha
    have hb' := (((action_derivative hu hb hγ ht').sub_const (F τ)).const_mul G).const_mul p
    have heq (r) (hr : r ∈ Icc 0 T) (hh : τ < r) : |F r - F τ| = F r - F τ :=
      abs_of_pos (sub_pos.mpr (hJ hτ hr hh))
    refine (ha.sub hb').congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hl)] with r hr hr'
      simp only [H,heq r hr hr']
      rfl
    · simp only [H,heq t ht' hl]
      rfl
  unfold H at he
  rw [abs_of_nonneg (sub_nonneg.mpr
    (hJ.monotoneOn hτ ht hτ.2))] at he
  exact sub_le_iff_le_add.mp he

end FengWangKac.Boltzmann.Continuation.Partial
