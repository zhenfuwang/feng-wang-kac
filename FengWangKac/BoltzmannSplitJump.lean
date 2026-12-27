import FengWangKac.BoltzmannLogSum
import FengWangKac.BoltzmannPairEntropy

/-! # Splitting the collision measure into one pair and all unused labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

open scoped ENNReal

theorem weighted_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν)
    {w : α → ℝ≥0∞} {g : β → ℝ≥0∞} (h : ∀ x, g (e x) = w x) :
    MeasurePreserving e (μ.withDensity w) (ν.withDensity g) := by
  refine ⟨e.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,← he.setLIntegral_comp_preimage_emb e.measurableEmbedding g s]
  simp only [h]

instance jump_sfinite {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (J : Jump μ) : SFinite J.law := by
  unfold Jump.law
  infer_instance

theorem split_jump (W : Rate) (h : i ≠ j) :
    MeasurePreserving (splitEvent h) (W.particle h).law (W.pair.law.prod volume) := by
  rw [Jump.law,Jump.law,prod_withDensity_left W.pair.measurable.ennreal_ofReal]
  exact weighted_equiv (splitEvent_preserving h) fun _ => rfl

theorem jump_before (h : i ≠ j) (x : Event) (y : Others i j) :
    ((splitEvent h).symm (x,y)).1 = (separate h).symm (before x,y) := by
  rfl

theorem jump_event (h : i ≠ j) (x : Event) (y : Others i j) :
    event i j ((splitEvent h).symm (x,y)) = x :=
  congrArg Prod.fst ((splitEvent h).apply_symm_apply (x,y))

theorem jump_after (W : Rate) (h : i ≠ j) (x : Event) (y : Others i j) :
    (W.particle h).target ((splitEvent h).symm (x,y)) =
      (separate h).symm (after x,y) := by
  change ((splitEvent h).symm
    ((MeasurableEquiv.prodCongr reversal (MeasurableEquiv.refl _))
      (splitEvent h ((splitEvent h).symm (x,y))))).1 = _
  rw [MeasurableEquiv.apply_symm_apply]
  change ((splitEvent h).symm (reversal x,y)).1 = _
  rw [jump_before,before_reverse]

theorem logFlux_eq (W : Rate) (hf : PositiveDensity f) (h : i ≠ j)
    (F : Configuration n → ℝ) (x : Attempt n) :
    (W.particle h).logFlux F (tensorDensity f) x =
      logJump (F x.1) (F ((W.particle h).target x)) (gainRatio f (event i j x)) := by
  rw [Jump.logFlux,likelihood,likelihood,div_div_div_comm,Rate.particle_target,
    tensor_ratio hf h,logJump]

theorem split_logFlux (W : Rate) (hf : PositiveDensity f) (h : i ≠ j)
    (F : Configuration n → ℝ) (x : Event) (y : Others i j) :
    (W.particle h).logFlux F (tensorDensity f) ((splitEvent h).symm (x,y)) =
      logJump (F ((separate h).symm (before x,y))) (F ((separate h).symm (after x,y)))
        (gainRatio f x) := by
  rw [logFlux_eq W hf h,jump_before,jump_after,jump_event]

end FengWangKac.Boltzmann
