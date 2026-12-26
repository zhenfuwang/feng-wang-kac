import FengWangKac.KacFisherPropagationCompact
import FengWangKac.KacProductComparison
import FengWangKac.KacTestTime

/-!
# Stability of particle Fisher bounds in the weak formulation

Convergence on smooth compact scalar tests suffices to pass a
distributional Fisher bound. In particular, an almost-everywhere
bound for a weak solution holds at every nonnegative time, with no
continuity assumption on the score.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {I : ℝ}

namespace ParticleFisherBound

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : Configuration N → ℝ}
  {G : ι → Configuration N → ℝ} {b : ι → ℝ}

private theorem compact_div {X : Configuration N → Velocity} (hx : ContDiff ℝ 1 X)
    (hk : HasCompactSupport X) (i : Fin N) : HasCompactSupport (particleDivergence X i) := by
  have h (k : Fin 3) :
      HasCompactSupport (fun V => particleGradient (fun W => X W k) i V k) := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have hi : HasCompactSupport (fun W => X W k) := hk.comp_left (g := P) (map_zero _)
    have hd : Differentiable ℝ (fun W => X W k) :=
      P.differentiable.comp (hx.differentiable le_rfl)
    exact (compact_particleGradient hd hi i).comp_left (g := P) (map_zero _)
  unfold particleDivergence
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem of_smooth_limit (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (hg : ∀ᶠ n in l, (∀ᵐ V ∂volume, 0 ≤ G n V) ∧ (∫ V, G n V) = 1)
    (hw : ∀ ψ : Configuration N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ V, ψ V * G n V) l (𝓝 (∫ V, ψ V * F V)))
    (hb : Tendsto b l (𝓝 I)) (hf : ∀ᶠ n in l, ParticleFisherBound (G n) (b n)) :
    ParticleFisherBound F I := by
  intro i X hx hk
  have hdiv := KacFisherPropagation.continuous_test_limit hn hm hg hw
    (continuous_particleDivergence hx i) (compact_div hx hk i)
  have hsq := KacFisherPropagation.continuous_test_limit hn hm hg hw
    (hx.continuous.norm.pow 2) (hk.comp_left (g := fun x => ‖x‖ ^ 2) (by simp))
  exact le_of_tendsto_of_tendsto hdiv.abs (hb.mul hsq.sqrt)
    (hf.mono fun _ h => h i X hx hk)

end ParticleFisherBound

variable {F : ℝ → Configuration N → ℝ}

theorem IsWeakKacSolution.fisher_everywhere (hw : IsWeakKacSolution F)
    (hf : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ParticleFisherBound (F s) I) {t : ℝ}
    (ht : 0 ≤ t) : ParticleFisherBound (F t) I := by
  have hex (n : ℕ) : ∃ r ∈ Ioo t (t + 1 / ((n:ℝ)+1)), ParticleFisherBound (F r) I := by
    have hs : Ioo t (t + 1 / ((n:ℝ)+1)) ⊆ Ioi 0 := fun _ h => ht.trans_lt h.1
    have hlt : t < t + 1 / ((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    exact Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlt)).ne'
      (ae_restrict_of_ae_restrict_of_subset hs hf)
  choose r hr hfr using hex
  have hi (n) : r n ∈ Icc 0 (t+1) := by
    have h : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨ht.trans (hr n).1.le,(hr n).2.le.trans (add_le_add_left h _)⟩
  have hl : Tendsto r atTop (𝓝 t) := by
    have hu := (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hr n).1.le) (fun n => (hr n).2.le)
  refine ParticleFisherBound.of_smooth_limit (l := atTop) (G := fun n => F (r n))
    (hw.nonneg t ht) (hw.mass t ht)
    (Eventually.of_forall fun n => ⟨hw.nonneg _ (hi n).1,hw.mass _ (hi n).1⟩) ?_
    tendsto_const_nhds (Eventually.of_forall hfr)
  intro ψ hψ hk
  exact (hw.continuous_compact_test hψ hk (show 0 ≤ t + 1 by linarith) t
    ⟨ht,by linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hi⟩)

/-- No choice of weak score has to converge. Only the scalar tests and
the numerical Fisher bounds are passed to the limit. -/
theorem UniformParticleFisher.of_weak_approximation {ι : Type*} {l : Filter ι} [l.NeBot]
    {G : ι → ℝ → Configuration N → ℝ} {b : ι → ℝ}
    (hw : IsWeakKacSolution F) (hI : 0 ≤ I) (hb : Tendsto b l (𝓝 I))
    (ha : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∀ᶠ n in l, (∀ᵐ V ∂volume, 0 ≤ G n t V) ∧ (∫ V, G n t V) = 1 ∧
        ParticleFisherBound (G n t) (b n)) ∧
      (∀ ψ : Configuration N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Tendsto (fun n => ∫ V, ψ V * G n t V) l (𝓝 (∫ V, ψ V * F t V)))) :
    UniformParticleFisher F := by
  refine ⟨I,hI,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ha] with t ht ha
  exact ParticleFisherBound.of_smooth_limit (G := fun n => G n t)
    (hw.nonneg t (le_of_lt ht)) (hw.mass t (le_of_lt ht))
    (ha.1.mono fun _ h => ⟨h.1,h.2.1⟩) ha.2 hb (ha.1.mono fun _ h => h.2.2)

end FengWangKac
