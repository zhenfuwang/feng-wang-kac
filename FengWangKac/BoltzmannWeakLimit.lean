import FengWangKac.BoltzmannTestLimit

/-! # Time integration and removal of both cutoffs in the weak equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {D : ℝ}

namespace GaussianDatum

theorem time_limit (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hg : TestBound G D) (hm : MemLp G 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => action b γ G (hf.solution hn hb hγ s)) volume 0 t ∧
    Tendsto (fun ε => ∫ s in (0:ℝ)..t, hf.approxAction hn hb hγ G ε s)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ s in (0:ℝ)..t, action b γ G (hf.solution hn hb hγ s))) := by
  let X := hf.approxAction hn hb hγ G
  let Y := fun s => action b γ G (hf.solution hn hb hγ s)
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let B := ∫ V : Configuration n, profile C a V * generatorBound b γ D V
  have hi : Integrable (fun _ => B) μ := integrableOn_const (by simp [Real.volume_Ioc])
  have hm' (ε) : AEStronglyMeasurable (X ε) μ :=
    (hf.approx_continuous hn hb hγ hm ε).aestronglyMeasurable
  have he : ∀ᵐ s ∂μ, Tendsto (fun ε => X ε s) (𝓝[>] (0:ℝ)) (𝓝 (Y s)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
    exact hf.action_limit hn hb hl hγ hg hs.1.le
  have hd (ε) : ∀ᵐ s ∂μ, ‖X ε s‖ ≤ B := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
    exact hf.approx_bound hn hb hl hγ hg ε hs.1.le
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm' he) ?_,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm')
      (Eventually.of_forall hd) hi he⟩
  filter_upwards [he,ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs hs'
  exact le_of_tendsto' hs.norm fun ε => hf.approx_bound hn hb hl hγ hg ε hs'.1.le

theorem weak (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hd : ContDiff ℝ 2 G) (hc : HasCompactSupport G)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => action b γ G (hf.solution hn hb hγ s)) volume 0 t ∧
    (∫ V, G V * hf.solution hn hb hγ t V) = (∫ V, G V * tensorDensity f V) +
      ∫ s in (0:ℝ)..t, action b γ G (hf.solution hn hb hγ s) := by
  obtain ⟨D,hg⟩ := test_bound hd hc
  have hm : MemLp G 2 := hd.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨hi,he⟩ := hf.time_limit hn hb hl hγ hg hm ht
  have hx := (strong_limit hn hb hγ ht (hf.initial n)).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := hm.toLp G))
  simp only [test_eq _ hm] at hx
  have he₀ : (∫ V, G V * tensorDensity f V) = ∫ V, G V * hf.initial n V := by
    exact integral_congr_ae ((hf.initial_ae n).mono fun _ hv => congrArg (_ * ·) hv.symm)
  rw [he₀]
  refine ⟨hi,tendsto_nhds_unique_of_eventuallyEq hx (he.const_add _) ?_⟩
  exact Eventually.of_forall fun ε => hf.approx_weak hn hb hγ hm ε t

end GaussianDatum
end FengWangKac.Boltzmann
