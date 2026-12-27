import FengWangKac.BoltzmannOperator
import FengWangKac.Renyi

/-! # The pair kernel, its one-coordinate projection and the centered kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}


def gainRatio (f : Velocity → ℝ) (x : Event) :=
  product f f (after x) / product f f (before x)

def excess (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * (gainRatio f (p,σ) - 1) ∂surface

def projection (W : Rate) (f : Velocity → ℝ) (v : Velocity) :=
  ∫ w, excess W f (v,w) * f w

def centered (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  excess W f p - projection W f p.1 - projection W f p.2

theorem product_pos (hf : PositiveDensity f) (p : Pair) : 0 < product f f p :=
  mul_pos (hf.pos _) (hf.pos _)

theorem gainRatio_pos (hf : PositiveDensity f) (x : Event) : 0 < gainRatio f x :=
  div_pos (product_pos hf _) (product_pos hf _)

theorem product_swap (f : Velocity → ℝ) (p : Pair) : product f f p.swap = product f f p :=
  mul_comm _ _

theorem gainRatio_exchange (f : Velocity → ℝ) (x : Event) :
    gainRatio f (exchange x) = gainRatio f x := by
  rw [gainRatio,after_exchange,before_exchange,product_swap,product_swap,gainRatio]

theorem excess_swap (W : Rate) (f : Velocity → ℝ) (p : Pair) :
    excess W f p.swap = excess W f p := by
  let R : Orthogonal := LinearIsometryEquiv.neg ℝ
  have he := (turn_preserving R).integral_comp'
    (fun σ => W (p.swap,σ) * (gainRatio f (p.swap,σ) - 1))
  unfold excess
  rw [← he]
  exact integral_congr_ae (ae_of_all _ fun σ => congrArg₂ (· * ·)
    (W.exchange_eq (p,σ)) (congrArg (· - 1) (gainRatio_exchange f (p,σ))))

theorem centered_swap (W : Rate) (f : Velocity → ℝ) (p : Pair) :
    centered W f p.swap = centered W f p := by
  rw [centered,excess_swap,centered]
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem excess_product (hf : PositiveDensity f) (W : Rate) (p : Pair) :
    excess W f p * product f f p = W.pair.generator (product f f) p := by
  rw [excess,← integral_mul_const,Jump.generator]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_assoc,sub_mul,one_mul,Jump.move,Rate.pair_target,gainRatio]
  change W (p,σ) * (product f f (after (p,σ)) / product f f p * product f f p -
    product f f p) = _
  rw [div_mul_cancel₀ _ (product_pos hf p).ne']
  rfl

theorem projection_product (hf : PositiveDensity f) (W : Rate) (v : Velocity) :
    projection W f v * f v = Q W f f v := by
  rw [projection,Q,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← excess_product hf]
  simp only [product]
  ring

theorem projection_eq (hf : PositiveDensity f) (W : Rate) (v : Velocity) :
    projection W f v = Q W f f v / f v :=
  (eq_div_iff (hf.pos v).ne').mpr (projection_product hf W v)

end FengWangKac.Boltzmann
