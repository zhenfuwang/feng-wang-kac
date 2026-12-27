import FengWangKac.BoltzmannDynamicMarginal

/-! # Continuity of the production of a separate bounded rate along the flow -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

theorem particle_log_time (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hx : Band volume S d M x) (T : ℝ) :
    Continuous (fun t : Icc (0:ℝ) T => hs.particleLog (hs.flow_band hn hw hx t.property.1)) := by
  let H := particleForm hn hw
  let P := d⁻¹*(‖H.op‖*‖x‖)
  apply LipschitzWith.continuous (K := P.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
  refine (hs.particleLog_sub _ _).trans ?_
  have h := H.flow_sub x t.property.1 s.property.1
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hx.floor.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)

theorem reference_log_time (hs : Sector S R) (hr : TimeReference u q 0 T R c m) :
    Continuous (fun t : Icc (0:ℝ) T => hs.referenceLog hr t.property) := by
  let P := ‖hs.constant (n * (m/c))‖
  apply LipschitzWith.continuous (K := P.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
  refine (hs.referenceLog_sub hr _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)

theorem log_pairs_time (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hw' : W'.pair.Bounded K') (hx : Band volume S d M x)
    (hr : TimeReference u q 0 T R c m) :
    ContinuousOn (fun t => normalization n *
      pairs (logPair W' ((particleForm hn hw).flow t x) (tensorDensity (u t)))) (Icc 0 T) := by
  let X := fun t : Icc (0:ℝ) T => (particleForm hn hw).flow t x
  let Y := fun t : Icc (0:ℝ) T => hs.particleLog (hs.flow_band hn hw hx t.property.1) -
    hs.referenceLog hr t.property
  have hc : Continuous X := ((particleForm hn hw).continuous x).comp continuous_subtype_val
  have hy : Continuous Y := (particle_log_time hs hn hw hx T).sub (reference_log_time hs hr)
  have hi : Continuous (fun t => (n:ℝ)⁻¹ * ⟪-(particleForm hn hw').op (X t),Y t⟫_ℝ) :=
    continuous_const.mul ((((particleForm hn hw').op.continuous.comp hc).neg).inner hy)
  rw [continuousOn_iff_continuous_restrict]
  refine hi.congr fun t => ?_
  have ht := t.property
  have hb := hs.flow_band hn hw hx ht.1
  have hf := hr.density t ht
  have hl (v : Velocity) (hv : ‖v‖ ≤ R) := log_bound hr.floor (hr.bounds t ht v hv)
  have he : ⇑(Y t) =ᵐ[volume] fun V => log (likelihood (X t) (tensorDensity (u t)) V) := by
    refine (Lp.coeFn_sub _ _).trans ?_
    refine EventuallyEq.trans ?_ (log_ratio_ae hb (tensorDensity_pos hf.pos))
    exact (hs.particleLog_ae hb).sub (hs.referenceLog_ae hr ht)
  rw [hs.logarithmic_test hn hw' hf hl hb he]
  simp only [restrict_apply,normalization,mul_assoc]

theorem production_time (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hw' : W'.pair.Bounded K') (hs : Sector S R) (hx : Band volume S d M x) (k : Fin n) :
    ContinuousOn (fun t => production W' ((particleForm hn hw).flow t x) (u t) k)
      (Icc 0 T) := by
  have hi := log_pairs_time hs hn hw hw' hx (h.reference hb hγ R)
  refine (hi.sub (marginal_time h hn hw hw' hs hx k)).congr ?_
  intro t ht
  simp only [freeze_eq u ht,production]

end Packets.Dynamic

end FengWangKac.Boltzmann
