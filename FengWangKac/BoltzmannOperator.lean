import FengWangKac.BoltzmannJumpTest

/-!
# The spatially homogeneous Boltzmann operator

The bilinear expression uses the full rate relative to surface measure.
Its weak form averages both outgoing labels.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

def product (f g : Velocity → ℝ) (p : Pair) := f p.1 * g p.2

def Q (W : Rate) (f g : Velocity → ℝ) (v : Velocity) :=
  ∫ w, W.pair.generator (product f g) (v,w)

theorem Q_eq (W : Rate) (f g : Velocity → ℝ) (v : Velocity) :
    Q W f g v = ∫ w, ∫ σ, W ((v,w),σ) *
      (f (outgoing (v,w) σ).1 * g (outgoing (v,w) σ).2 - f v * g w) ∂surface := by
  simp only [Q,Jump.generator,Jump.move,Rate.pair_target,after,product]
  rfl

theorem Q_integrable (hb : W.pair.Bounded L) (hf : Integrable f) (hg : Integrable g) :
    Integrable (Q W f g) :=
  (hb.generator (f := product f g) (hf.mul_prod hg)).integral_prod_left

theorem Q_mass (hb : W.pair.Bounded L) (hf : Integrable f) (hg : Integrable g) :
    (∫ v, Q W f g v) = 0 := by
  have hi : Integrable (product f g) := hf.mul_prod hg
  exact (integral_prod _ (hb.generator hi)).symm.trans (hb.mass hi)

def collisionChange (φ : Velocity → ℝ) (x : Event) :=
  φ (after x).1 + φ (after x).2 - φ (before x).1 - φ (before x).2

def firstChange (f g φ : Velocity → ℝ) (x : Event) :=
  (φ (after x).1 - φ (before x).1) * product f g (before x)

theorem first_change (hb : W.pair.Bounded L) (hf : Integrable f) (hg : Integrable g)
    (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) :
    Integrable (firstChange f g φ) W.law ∧
    (∫ v, φ v * Q W f g v) = ∫ x, firstChange f g φ x ∂W.law := by
  have hi : Integrable (product f g) := hf.mul_prod hg
  let ψ : Pair → ℝ := fun p => φ p.1
  have hp : AEStronglyMeasurable ψ volume := (hm.comp measurable_fst).aestronglyMeasurable
  have ht (p) : ‖ψ p‖ ≤ C := hc _
  have he : firstChange f g φ = fun x => W.pair.move ψ x * product f g x.1 := by
    funext x
    rw [Jump.move,Rate.pair_target]
    rfl
  rw [he]
  refine ⟨hb.test_move hi hp ht,?_⟩
  have hI := (hb.generator hi).bdd_mul hp ⟨C,ht⟩
  refine Eq.trans ?_ (hb.test hi hp ht)
  refine Eq.trans ?_ (integral_prod _ hI).symm
  simp only [Q,ψ,integral_const_mul]

theorem Q_weak (hb : W.pair.Bounded L) (hf : Integrable f)
    (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) :
    Integrable (fun x => product f f (before x) * collisionChange φ x) W.law ∧
    (∫ v, φ v * Q W f f v) =
      (1/2:ℝ) * ∫ x, product f f (before x) * collisionChange φ x ∂W.law := by
  obtain ⟨hi,he⟩ := first_change hb hf hf hm hc
  have hi' := W.exchange_preserving.integrable_comp_of_integrable hi
  have hh : (fun x => product f f (before x) * collisionChange φ x) =
      fun x => firstChange f f φ x + (firstChange f f φ ∘ exchange) x := by
    funext x
    simp only [Function.comp_apply,collisionChange,firstChange,after_exchange,before_exchange,product,
      Prod.fst_swap,Prod.snd_swap]
    ring
  rw [hh]
  refine ⟨hi.add hi',?_⟩
  rw [integral_add hi hi',he]
  simp only [Function.comp_apply,W.exchange_preserving.integral_comp']
  ring

end FengWangKac.Boltzmann
