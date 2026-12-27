import FengWangKac.BoltzmannLogDistance
import Mathlib.Analysis.Calculus.MeanValue

/-! # Time regularity of the entropy on invariant regions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}
variable {D : ℝ → Velocity → ℝ} {T s c m : ℝ}

open scoped NNReal

theorem Form.flow_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : Form E) (z : E) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ‖H.flow t z - H.flow s z‖ ≤ ‖H.op‖ * ‖z‖ * |t-s| := by
  rw [← Real.norm_eq_abs]
  apply (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => H.flow r z) (f' := fun r => -H.op (H.flow r z))
    (fun r _ => (H.derivative z r).hasDerivWithinAt) _ hs ht
  intro r hr
  rw [norm_neg]
  exact (H.op.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (H.contraction hr z) (norm_nonneg _))

theorem log_pairing_sub {v w p q : State n} :
    |⟪x,v-p⟫_ℝ - ⟪y,w-q⟫_ℝ| ≤
      ‖x-y‖ * (‖v‖ + ‖p‖) + ‖y‖ * (‖v-w‖ + ‖p-q‖) := by
  rw [show ⟪x,v-p⟫_ℝ - ⟪y,w-q⟫_ℝ =
      ⟪x-y,v-p⟫_ℝ + ⟪y,(v-w)-(p-q)⟫_ℝ by
    simp only [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le _ _) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le _ _) (norm_nonneg _))))

theorem Sector.entropy_lipschitz (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : TimeReference u D a T R c m) (hx : Band volume S d M x) (ha : 0 ≤ a) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun s => normalizedEntropy ((particleForm hn hw).flow s x) (tensorDensity (u s)))
      (Icc a T) := by
  let H := particleForm hn hw
  let U := ‖H.op‖ * ‖x‖
  let P := ‖hs.constant (max |log d| |log M|)‖
  let B := ‖hs.constant (n * max |log c| |log m|)‖
  let Q := ‖hs.constant (n * (m/c))‖
  let K := (n:ℝ)⁻¹ * (U * (P+B) + ‖x‖ * (d⁻¹*U + Q))
  refine ⟨K.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro t ht s hs'
  have ht₀ := ha.trans ht.1
  have hs₀ := ha.trans hs'.1
  have h₁ := hs.flow_band hn hw hx ht₀
  have h₂ := hs.flow_band hn hw hx hs₀
  rw [hs.entropy_pairing hr ht h₁,hs.entropy_pairing hr hs' h₂,
    ← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    Real.norm_eq_abs]
  have hU := H.flow_sub x ht₀ hs₀
  have hp := (hs.particleLog_sub h₁ h₂).trans
    (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hx.floor.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg (t-s)))
  have h₃ := log_pairing_sub (x := H.flow t x) (y := H.flow s x)
    (v := hs.particleLog h₁) (w := hs.particleLog h₂)
    (p := hs.referenceLog hr ht) (q := hs.referenceLog hr hs')
  have h₄ := h₃.trans (add_le_add
    (mul_le_mul hU (add_le_add (hs.particleLog_bound h₁) (hs.referenceLog_bound hr ht))
      (by positivity) ((norm_nonneg _).trans hU))
    (mul_le_mul (H.contraction hs₀ x) (add_le_add hp (hs.referenceLog_sub hr ht hs'))
      (by positivity) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq (by
    dsimp only [K,U,P,B,Q]
    ring)

end FengWangKac.Boltzmann
