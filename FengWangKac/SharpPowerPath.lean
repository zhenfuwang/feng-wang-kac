import FengWangKac.SharpPowerScalar
import FengWangKac.SharpPowerPrimitive

/-!
# Smooth reference trajectories in the local power law

All space regularity of the score and the logarithmic time derivative
is imposed only at positive times. Local bounds may depend on the
compact set and the number of particles.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp

variable {N : ℕ} {F G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N} {T : ℝ}
  {K : Set (Configuration N)} {χ : Configuration N → ℝ} {p v : ℝ → ℝ}

structure PowerReference (G : ℝ → Configuration N → ℝ)
    (U : ℝ → Configuration N → Configuration N) (w : ℝ → Configuration N → ℝ)
    (T : ℝ) : Prop where
  pos : ∀ t ∈ Icc 0 T, ∀ V, 0 < G t V
  space : ∀ t ∈ Icc 0 T, Continuous (G t)
  time : ∀ V, ContinuousOn (fun s => G s V) (Icc 0 T)
  smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (G t)
  gradient : ∀ t ∈ Ioc 0 T, ∀ i V, particleGradient (G t) i V = G t V • U t V i
  deriv : ∀ t ∈ Ioc 0 T, ∀ V, HasDerivAt (fun s => G s V) (w t V * G t V) t
  rate : ∀ t ∈ Ioc 0 T, Continuous (w t)
  local_bounds : ∀ K : Set (Configuration N), IsCompact K →
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ),
      (∀ t ∈ Icc 0 T, ∀ V ∈ K, G t V ∈ Icc b B) ∧
      (∀ t ∈ Ioc 0 T, ∀ V ∈ K, ‖w t V‖ ≤ B ∧ ∀ i, ‖U t V i‖ ≤ B)

namespace PowerLocal

structure Path (p v : ℝ → ℝ) (T : ℝ) : Prop where
  range : ∀ t ∈ Icc 0 T, p t ∈ Icc 1 2
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt p (v t) t
  cont : ContinuousOn v (Icc 0 T)

theorem Path.continuousOn (h : Path p v T) : ContinuousOn p (Icc 0 T) :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

def multiplier (χ G : Configuration N → ℝ) (p : ℝ) (V : Configuration N) :=
  χ V * p * G V ^ (1 - p)

def spatial (K : Set (Configuration N)) (χ F G : Configuration N → ℝ) (p : ℝ) :=
  ∫ V in K, moment (χ V) (F V) (G V) p

def forcing (K : Set (Configuration N)) (χ F G w : Configuration N → ℝ) (p v : ℝ) :=
  ∫ V in K, source (χ V) (F V) (G V) p v (w V)

def derivative (K : Set (Configuration N)) (χ : Configuration N → ℝ)
    (n : ℕ) (F G w : Configuration N → ℝ) (p v : ℝ) :=
  -costRate (multiplier χ G p) (p - 1) n F +
    forcing K χ (particleMollify n F) G w p v

structure Bounds (K : Set (Configuration N)) (χ : Configuration N → ℝ)
    (F G w : ℝ → Configuration N → ℝ) (p v : ℝ → ℝ) (T M : ℝ) : Prop where
  pos : 0 < M
  lower : ∀ s ∈ Icc 0 T, ∀ n, ∀ V ∈ K, 0 < particleMollify n (F s) V
  value : ∀ s ∈ Icc 0 T, ∀ n, ∀ V ∈ K,
    ‖moment (χ V) (particleMollify n (F s) V) (G s V) (p s)‖ ≤ M
  partials : ∀ s ∈ Ioc 0 T, ∀ n, ∀ V ∈ K,
    ‖coefficient (χ V) (particleMollify n (F s) V) (G s V) (p s)‖ ≤ M ∧
    ‖source (χ V) (particleMollify n (F s) V) (G s V) (p s) (v s) (w s V)‖ ≤ M

theorem exists_bounds (hG : PowerReference G U w T) (hp : Path p v T)
    (hK : IsCompact K) (hχ : Continuous χ)
    {a A : ℝ} (ha : 0 < a)
    (hf : ∀ s ∈ Icc 0 T, ∀ n, ∀ V ∈ K, particleMollify n (F s) V ∈ Icc a A) :
    ∃ M, Bounds K χ F G w p v T M := by
  obtain ⟨b,hb,B,hB,hg,hw⟩ := hG.local_bounds K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.cont
  obtain ⟨M,hM,hm⟩ := compact_bounds ha hb A B R D B
  refine ⟨M,hM,fun s hs n V hV => ha.trans_le (hf s hs n V hV).1,?_,?_⟩
  · intro s hs n V hV
    exact (hm _ _ _ _ _ 0 (hR V hV) (hf s hs n V hV) (hg s hs V hV)
      (hp.range _ hs) (hD s hs) (by simpa using hB.le)).1
  · intro s hs n V hV
    have hs' := Ioc_subset_Icc_self hs
    exact (hm _ _ _ _ _ _ (hR V hV) (hf s hs' n V hV) (hg s hs' V hV)
      (hp.range _ hs') (hD s hs') (hw s hs V hV).1).2

end PowerLocal
end FengWangKac.Sharp
