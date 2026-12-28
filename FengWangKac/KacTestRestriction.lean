import FengWangKac.KacEnergyRestriction

/-! # Pathwise agreement on the initial energy sublevels -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def energyEvent (X : ℝ → Ω → Configuration N) (m : ℕ) : Set Ω :=
  {x | ‖energy (X 0 x)‖ ≤ m}

omit [MeasurableSpace Ω] in
theorem energyEvent_eventually (X : ℝ → Ω → Configuration N) (x : Ω) :
    ∀ᶠ m in atTop, x ∈ energyEvent X m :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖energy (X 0 x)‖)

theorem Sample.energyEvent_measurable (h : Sample W hn μ Q X) (m : ℕ) :
    MeasurableSet[h.filtration 0] (energyEvent X m) :=
  h.adapted le_rfl (contDiff_energy.continuous.measurable.norm measurableSet_Iic)

theorem Sample.test_restriction (h : Sample W hn μ Q X) {m : ℕ} {x : Ω}
    (hx : x ∈ energyEvent X m) (f : Configuration N → ℝ) (t : ℝ) :
    (testPair X f).1 (t,x) = (testPair X (restrictEnergy m f)).1 (t,x) ∧
    (testPair X f).2 t x = (testPair X (restrictEnergy m f)).2 t x := by
  have he (r : ℝ) : f =ᶠ[𝓝 (X r x)] restrictEnergy m f := by
    apply restrictEnergy_germ
    rw [h.energy_eq]
    exact hx
  refine ⟨noiseGradient_germ (he t),?_⟩
  have hd : (fun r => action f X (r,x)) = (fun r => action (restrictEnergy m f) X (r,x)) :=
    funext fun r => generator_germ (he r)
  change martingalePart f X t x = martingalePart (restrictEnergy m f) X t x
  rw [martingalePart,martingalePart,Ito.compensated,Ito.compensated,
    Ito.driftIntegral,Ito.driftIntegral,hd]
  simp only [observation,(he 0).eq_of_nhds,(he t).eq_of_nhds]

end FengWangKac.KacProcess
