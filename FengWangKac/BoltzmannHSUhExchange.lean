import FengWangKac.BoltzmannHSUhProduction

/-! # Exchange and reversal of the joint curvature test -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

/-- A single supporting frame is sampled at the test velocity v, and then
applied to the product at q. -/
def centerAt (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (v : Velocity) (q : Pair) :=
  centerEval p (e v) (k v) (Appendix.Regularized.slope f v) f q

/-- Change of both supporting frames during a collision. The pair on which
the curvature and the common score are evaluated stays fixed. -/
def centerChange (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (q q' : Pair) :=
  centerAt p e k f q'.1 q + centerAt p e k f q'.2 q -
    (centerAt p e k f q.1 q + centerAt p e k f q.2 q)

def centerBalance (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (x : Event) :=
  product f f (before x) * centerChange p e k f (before x) (after x)

theorem centerAt_swap (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (v : Velocity) (q : Pair) :
    centerAt p e k f v q.swap = centerAt p e k f v q := by
  unfold centerAt centerEval
  apply Finset.sum_congr rfl
  intro i _
  simp only [pairSlope,pairBend,Prod.fst_swap,Prod.snd_swap]
  ring

theorem center_integrable_pair (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hc : b.Cutoff) (hγ : VerySoft γ) (he : Measurable e) (hk : Measurable k)
    (hm : ∀ v, Maximizer p (curvature f v) (e v) (k v))
    {P Q : Event → Pair} (hP : Measurable P) (hQ : Measurable Q)
    (h₁ : ∀ x, pairSize (P x) = pairSize x.1)
    (h₂ : ∀ x, pairSize (Q x) = pairSize x.1) :
    Integrable (fun x => product f f (P x) * centerAt p e k f (Q x).1 (P x))
      (full b γ).law := by
  have hL := hf.nonneg
  refine cutoff_integrable hc hf.decay hγ
    (((mass_measurable hf.smooth.continuous).comp hP).mul
      (centerEval_measurable hf p he hk hQ.fst hP))
    (by positivity : 0 ≤ 162*C^2*(L+1)^5) (m₀ := 5) (fun x => ?_)
  have hx : energy (P x) = energy x.1 := add_left_cancel (h₁ x)
  have hy : linearEnergy (Q x).1 ≤ pairSize (P x) :=
    (pairSize_left _).trans ((h₂ x).trans (h₁ x).symm).le
  have hz := centerEval_bound hp hp' hf (hm (Q x).1) hy
  have hu := hf.slice.bounds.pair_upper (P x)
  rw [pairBell,hx] at hu
  rw [h₁] at hz
  rw [abs_mul,abs_of_pos (product_pos hf.density _)]
  exact (mul_le_mul hu hz (abs_nonneg _) ((product_pos hf.density _).le.trans hu)).trans_eq
    (by unfold pairBell; ring)

theorem center_reversal {W : Rate}
    (hg : Integrable (fun x => product f f (after x) *
       centerAt p e k f (before x).1 (after x)) W.law)
    (hl : Integrable (fun x => product f f (before x) *
       centerAt p e k f (before x).1 (before x)) W.law) :
    let u := fun x => product f f (before x) * (centerAt p e k f (after x).1 (before x) -
      centerAt p e k f (before x).1 (before x))
    Integrable u W.law ∧ (∫ x, u x ∂W.law) = ∫ x, centerEvent p e k f x ∂W.law := by
  have hr := W.reverse_preserving.integrable_comp_of_integrable hg
  simp only [Function.comp_def,after_reverse,before_reverse] at hr
  dsimp only
  simp only [mul_sub]
  refine ⟨hr.sub hl,?_⟩
  change _ = ∫ x, product f f (after x) * centerAt p e k f (before x).1 (after x) -
    product f f (before x) * centerAt p e k f (before x).1 (before x) ∂W.law
  rw [integral_sub hr hl,integral_sub hg hl,
    W.reverse_integral (fun q q' => product f f q * centerAt p e k f q'.1 q)]

theorem center_exchange_sum {W : Rate} {U V : Event → ℝ}
    (hu : Integrable U W.law) (he : V = fun x => U x + U (exchange x)) :
    Integrable V W.law ∧ (∫ x, V x ∂W.law) = 2 * ∫ x, U x ∂W.law := by
  have hv : Integrable (fun x => U (exchange x)) W.law :=
    W.exchange_preserving.integrable_comp_of_integrable hu
  rw [he]
  refine ⟨hu.add hv,?_⟩
  rw [integral_add hu hv,W.exchange_preserving.integral_comp',two_mul]

theorem center_exchange_eq (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) :
    let u := fun x => product f f (before x) * (centerAt p e k f (after x).1 (before x) -
      centerAt p e k f (before x).1 (before x))
    centerBalance p e k f = fun x => u x + u (exchange x) := by
  funext x
  simp only [centerBalance,centerChange,after_exchange,before_exchange,
    Prod.fst_swap,centerAt_swap,product,Prod.snd_swap]
  ring

theorem center_exchange {W : Rate}
    (hg : Integrable (fun x => product f f (after x) *
       centerAt p e k f (before x).1 (after x)) W.law)
    (hl : Integrable (fun x => product f f (before x) *
       centerAt p e k f (before x).1 (before x)) W.law) :
    Integrable (centerBalance p e k f) W.law ∧
    (∫ x, centerBalance p e k f x ∂W.law) =
      2 * ∫ x, centerEvent p e k f x ∂W.law := by
  obtain ⟨hi,hh⟩ := center_reversal hg hl
  obtain ⟨hv,he⟩ := center_exchange_sum hi (center_exchange_eq p e k f)
  exact ⟨hv,he.trans (congrArg (fun r : ℝ => 2*r) hh)⟩

/-- Reversal permits working entirely with the incoming product, and
exchange exhibits both choices of the observed particle. -/
theorem center_balance (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hc : b.Cutoff) (hγ : VerySoft γ) (he : Measurable e) (hk : Measurable k)
    (hm : ∀ v, Maximizer p (curvature f v) (e v) (k v)) :
    Integrable (centerBalance p e k f) (full b γ).law ∧
    (∫ x, centerBalance p e k f x ∂(full b γ).law) =
      2 * ∫ x, centerEvent p e k f x ∂(full b γ).law := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hb : Measurable before := measurable_fst
  have hg := center_integrable_pair hp hp' hf hc hγ he hk hm ha hb
    (fun x => pairSize_outgoing _ _) (fun _ => rfl)
  have hl := center_integrable_pair hp hp' hf hc hγ he hk hm hb hb
    (fun _ => rfl) (fun _ => rfl)
  exact center_exchange hg hl

theorem production_of_center_balance {d : ℝ} (hp : 1 < p) (hp' : p ≤ 2)
    (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff) (hγ : VerySoft γ)
    (hu : ∀ (e : Velocity → Axes) (k : Velocity → coeff), Measurable e → Measurable k →
      (∀ v, Maximizer p (curvature f v) (e v) (k v)) →
      (∫ x, centerBalance p e k f x ∂(full b γ).law) ≤ 2*d) :
    Production b γ p f d := by
  refine production_of_center hp hp' hf hb hc hγ (fun e k he hk hm => ?_)
  have hd := hu e k he hk hm
  rw [(center_balance hp hp' hf hc hγ he hk hm).2] at hd
  linarith only [hd]

end Fisher.Hessian
end FengWangKac.Boltzmann
