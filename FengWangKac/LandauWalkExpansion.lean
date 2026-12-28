import FengWangKac.LandauWalkChain

/-! # Finite differential expansions under a jump -/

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

variable {W : Field} {F G : Params → ℝ} {θ : Params}

abbrev Profile := {f : Velocity → ℝ // ContDiff ℝ ∞ f}

inductive Expansion (W : Field) (n : ℕ) : (Profile → Params → ℝ) → Prop
  | atom (I : Word) (hI : I.length ≤ n) :
      Expansion W n (fun f => partialD I f.val ∘ jump W)
  | add {H H'} : Expansion W n H → Expansion W n H' →
      Expansion W n (fun f θ => H f θ + H' f θ)
  | mul {F : Params → ℝ} {H} : ContDiff ℝ ∞ F → Expansion W n H →
      Expansion W n (fun f θ => F θ * H f θ)

variable {H H' : Profile → Params → ℝ}

theorem Expansion.sum {B : Fin 3 → Profile → Params → ℝ} (hb : ∀ j, Expansion W n (B j)) :
    Expansion W n (fun f θ => ∑ j, B j f θ) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact (hb _).add ((hb _).add (hb _))

theorem Expansion.inc (he : Expansion W n H) : Expansion W (n+1) H := by
  induction he with
  | atom I hi => exact atom I (Nat.le_succ_of_le hi)
  | add _ _ ha hb => exact ha.add hb
  | mul hc _ ha => exact ha.mul hc

theorem Expansion.regular (he : Expansion W n H) (hW : ContDiff ℝ ∞ W) (g : Profile) :
    ContDiff ℝ ∞ (H g) := by
  induction he with
  | atom I _ => exact (smooth g.property I).comp (jump_smooth hW)
  | add _ _ ha hb => exact ha.add hb
  | mul hc _ ha => exact hc.mul ha

def crossTerms (W : Field) (i : Fin 3) (I : Word) (g : Profile) (θ : Params) :=
  ∑ j, jac W i j θ * partialD (j::I) g.val (jump W θ)

theorem cross_expansion (hW : ContDiff ℝ ∞ W) (hi : I.length ≤ n) (i : Fin 3) :
    Expansion W (n+1) (crossTerms W i I) :=
  Expansion.sum (B := fun j g θ => jac W i j θ * partialD (j::I) g.val (jump W θ))
    fun j => (Expansion.atom (W := W) (j::I) (Nat.succ_le_succ hi)).mul (jac_smooth hW i j)

theorem Expansion.derivative (he : Expansion W n H) (hW : ContDiff ℝ ∞ W) (i : Fin 3) :
    Expansion W (n+1) (fun f => dx i (H f)) := by
  induction he with
  | atom I hi =>
    have he : (fun g : Profile => dx i (partialD I g.val ∘ jump W)) =
        fun g θ => (partialD (i::I) g.val ∘ jump W) θ + θ.1 * crossTerms W i I g θ :=
      funext fun g => funext (chain hW (smooth g.property I) i)
    rw [he]
    exact (atom (i::I) (Nat.succ_le_succ hi)).add ((cross_expansion hW hi i).mul contDiff_fst)
  | @add H H' ha hb ia ib =>
    have he : (fun g => dx i (fun θ => H g θ + H' g θ)) =
        fun g θ => dx i (H g) θ + dx i (H' g) θ := by
      funext g ⟨r,w,x⟩
      exact D_add ((atSpace_smooth (ha.regular hW g) r w).differentiable (by simp))
        ((atSpace_smooth (hb.regular hW g) r w).differentiable (by simp)) _ _
    rw [he]
    exact ia.add ib
  | @mul F H hc ha ia =>
    have he : (fun g => dx i (fun θ => F θ * H g θ)) =
        fun g θ => dx i F θ * H g θ + F θ * dx i (H g) θ := by
      funext g ⟨r,w,x⟩
      exact D_mul ((atSpace_smooth hc r w).differentiable (by simp))
        ((atSpace_smooth (ha.regular hW g) r w).differentiable (by simp)) _ _
    rw [he]
    exact (ha.inc.mul (dx_smooth hc i)).add (ia.mul hc)

theorem Expansion.row (he : Expansion W n H) :
    ∃ A : Params → Jet n →L[ℝ] ℝ, ContDiff ℝ ∞ A ∧
      ∀ g : Profile, ∀ θ, H g θ = A θ (bundle n g.val (jump W θ)) := by
  induction he with
  | atom I hi => exact ⟨fun _ => EuclideanSpace.proj ⟨I,hi⟩,contDiff_const,fun _ _ => rfl⟩
  | add _ _ ia ib =>
    obtain ⟨A,hA,ea⟩ := ia
    obtain ⟨B,hB,eb⟩ := ib
    exact ⟨_,hA.add hB,fun g θ => congrArg₂ (· + ·) (ea g θ) (eb g θ)⟩
  | @mul F H hc _ ia =>
    obtain ⟨A,hA,ea⟩ := ia
    exact ⟨_,hc.smul hA,fun g θ => congrArg (F θ * ·) (ea g θ)⟩

end Walk

end Landau

end FengWangKac
