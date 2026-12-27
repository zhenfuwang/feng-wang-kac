import FengWangKac.SharpLowerCentered

/-! # Decomposition of the first correction into a centered part and two rows -/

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

theorem gap_test_sub (h : EntropyPair F G) (hx : Test X) (hy : Test Y) :
    gap F G (fun V => X V - Y V) = gap F G X - gap F G Y := by
  have hi := h.integrable_left.sub' h.integrable_right
  simp_rw [gap,mul_sub (F _ - G _)]
  exact integral_sub (hx.integrable_mul hi) (hy.integrable_mul hi)

theorem gap_test_const (h : EntropyPair F G) (hx : Test X) (c : ℝ) :
    gap F G (fun V => X V + c) = gap F G X := by
  have hi := h.integrable_left.sub' h.integrable_right
  simp_rw [gap,mul_add]
  rw [integral_add (hx.integrable_mul hi) (hi.mul_const _),integral_mul_const,
    integral_sub h.integrable_left h.integrable_right,h.mass,h.reference_mass,sub_self,
    zero_mul,add_zero]

def oneGap (hn : 1 ≤ n) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (φ : Velocity → ℝ) := gap (marginalDensity hn F) (tensorDensity f) (fun V => φ (V 0))

theorem Bounds.one_gap (h : Bounds l L D p M F f) (hn : 1 ≤ n) (hk : Test φ)
    (i : Fin n) :
    gap F (tensorDensity f) (fun V => φ (V i)) = oneGap hn F f φ := by
  let hf := h.profile.toPositiveDensity
  let μ := (hf.law : Measure Velocity)
  let e : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hi := (hk.comp (measurable_pi_apply i)).integrable_mul h.law.pair.integrable_left
  have hj := (hk.comp (measurable_pi_apply i)).integrable_mul h.law.pair.integrable_right
  obtain ⟨he,he'⟩ := marginal_test hf h.law.pair h.law.exchangeable hn e
    (hk.meas.comp (measurable_pi_apply (0 : Fin 1)))
  have ht := product_test hf (measurePreserving_eval (fun _ : Fin n => μ) i) hk.meas
  have hs := product_test hf (measurePreserving_eval (fun _ : Fin 1 => μ) 0) hk.meas
  rw [oneGap,gap_eq hi hj,gap_eq (X := fun V => φ (V 0)) (he.mp hi) (hs.1.mpr (ht.1.mp hj))]
  exact congrArg₂ (· - ·) he' (ht.2.trans hs.2.symm)

def Sample.rowError (s : Sample u) (φ : Velocity → ℝ) :=
  ((s.n:ℝ)-1) * oneGap s.pos s.density s.ref φ

theorem Control.decompose (h : Control l L D p M J u) (s : Sample u) (hk : Test K) :
    let μ := (h.measure s : Measure Velocity)
    s.error K = s.error (center μ K) + 2 * s.rowError (rowMean μ K) := by
  intro μ
  have hd := h.bounds s
  let i : Fin s.n := ⟨0,s.pos⟩
  let j : Fin s.n := ⟨1,s.size⟩
  have hij : i ≠ j := by simp [i,j]
  have hr : Test (rowMean μ K) := hk.int μ
  have hx : Test (fun V : Configuration s.n => K (V i,V j)) := hk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hi : Test (fun V : Configuration s.n => rowMean μ K (V i)) := hr.comp (measurable_pi_apply i)
  have hj : Test (fun V : Configuration s.n => rowMean μ K (V j)) := hr.comp (measurable_pi_apply j)
  have hp := hd.law.pair
  rw [Sample.error,Sample.error,Sample.rowError,← hd.label_gap s.size hk hij,
    ← hd.label_gap s.size (center_test hk μ) hij]
  unfold Rosenthal.center
  rw [gap_test_const hp ((hx.sub hi).sub hj),gap_test_sub hp (hx.sub hi) hj,
    gap_test_sub hp hx hi]
  have he (k : Fin s.n) :
      gap s.density (tensorDensity s.ref) (fun V => rowMean μ K (V k)) =
        oneGap s.pos s.density s.ref (rowMean μ K) := hd.one_gap s.pos hr k
  rw [he i,he j]
  ring

end FengWangKac.Sharp.Lower
