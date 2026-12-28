import FengWangKac.LandauPiece
import FengWangKac.HigherBernsteinLeibniz

/-! # Finite Euclidean jets for centered diffusion steps -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

abbrev Field := Velocity × Velocity → Velocity
abbrev Params := ℝ × Velocity × Velocity

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {H H' : (Velocity → ℝ) → Params → ℝ}

abbrev Index (n : ℕ) := {I : Word // I.length ≤ n}

instance indexFinite (n : ℕ) : Finite (Index n) := by
  let φ : (Σ k : Fin (n+1), Fin k.val → Fin 3) → Index n :=
    fun l => ⟨List.ofFn l.2,by simpa using Nat.le_of_lt_succ l.1.isLt⟩
  apply Finite.of_surjective φ
  rintro ⟨I,hI⟩
  exact ⟨⟨⟨I.length,Nat.lt_succ_of_le hI⟩, I.get⟩,Subtype.ext (List.ofFn_get I)⟩

instance indexFintype (n : ℕ) : Fintype (Index n) := Fintype.ofFinite _

abbrev Jet (n : ℕ) := EuclideanSpace ℝ (Index n)

def bundle (n : ℕ) (f : Velocity → ℝ) (x : Velocity) : Jet n :=
  WithLp.toLp 2 fun I => partialD I.val f x

@[simp] theorem bundle_apply (n : ℕ) (f : Velocity → ℝ) (x : Velocity) (I : Index n) :
    bundle n f x I = partialD I.val f x := rfl

theorem bundle_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (bundle n f) :=
  (contDiff_piLp 2).mpr fun I => smooth hf I.val

theorem component (hI : I.length ≤ n) (f : Velocity → ℝ) (x : Velocity) :
    |partialD I f x| ≤ ‖bundle n f x‖ := by
  simpa using PiLp.norm_apply_le (bundle n f x) ⟨I,hI⟩

theorem bundle_bound (hb : ∀ I : Word, I.length ≤ n → |partialD I f x| ≤ B) :
    ‖bundle n f x‖ ≤ √(Fintype.card (Index n) * B^2) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Index n, B^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using hb i.val i.property) _
    _ = _ := by simp

def jump (W : Field) (θ : Params) := θ.2.2 + θ.1 • W θ.2

def shift (W : Field) (r : ℝ) (w x : Velocity) := jump W (r,w,x)

theorem jump_smooth (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (jump W) :=
  contDiff_snd.snd.add (contDiff_fst.smul (hW.comp contDiff_snd))

theorem shift_smooth (hW : ContDiff ℝ ∞ W) (r : ℝ) (w : Velocity) :
    ContDiff ℝ ∞ (shift W r w) :=
  (jump_smooth hW).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

end Walk

end Landau

end FengWangKac
