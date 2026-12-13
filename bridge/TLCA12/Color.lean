import TLCA12.InterfaceCriterion

/-!
Read a free ground constructor as its own coordinate. A block protecting
a fixed readout carries no private coordinates. Peng's Good rules can
therefore insert or remove this block at a judgment boundary.
-/
namespace TLCA12.Color
open FomegaCollapse Interface

variable {K : List Kind} {j : Kind}

def index : {K : List Kind} → {j : Kind} → KVar K j → Nat
  | _, _, .top => 0
  | _, _, .old x => index x + 1

def locate : (K : List Kind) → Nat → Option (KVar K .star)
  | [], _ => none
  | .star :: _, 0 => some .top
  | .arr .. :: _, 0 => none
  | _ :: K, i+1 => (locate K i).map KVar.old

theorem lookup (x : KVar K .star) : locate K (index x) = some x := by
  induction K with
  | nil => cases x
  | cons j K ih =>
    cases x with
    | top => rfl
    | old y => cases j <;> simp [locate,index,ih]

def flag (i : Nat) : Tree := .sel i .base .base

open Code in
def code (t : Tree) := pair I (pair I (cl% (fun u _x _y => treeAct •ₐ ofTree t •ₐ u)))

def opaqueTree (t : Tree) : Form :=
  { Form.atom with read := fun u _ _ => t.act u }

open Code in
theorem real (t : Tree) : (opaqueTree t).Real (code t) where
  pos := Form.singleton_valid _
  core := Form.singleton_valid _
  pm := Form.singleton_modest
  nm := Form.singleton_modest
  nat := by intros; exact Tree.act_comp ..
  read := by intros; simp [Form.rc, code, opaqueTree]

noncomputable def named (K : List Kind) : Env Form K
  | .star, x => opaqueTree (flag (index x))
  | .arr _ _, x => model.baseEnv K x

theorem namedOk (K : List Kind) : model.EnvOk (named K) := by
  intro i x
  cases i with
  | star => exact ⟨_,real _⟩
  | arr => exact model.baseOk K x

def coat (t : Tree) : Tree := .blk (t.act Dim.wk)

theorem coat_act (t : Tree) (u : Dim) : (coat t).act u = coat (t.act u) := by
  simp only [coat,Tree.act_blk,Tree.act_comp,Dim.wk_lift]

inductive Simple (K : List Kind) where
  | atom (x : KVar K .star)
  | arr (a b : Simple K)

namespace Simple

def source : Simple K → Con K .star
  | .atom x => .var x
  | .arr a b => .arr a.source b.source

def paint : Simple K → Tree
  | .atom x => flag (index x)
  | .arr a b => .arr (coat a.paint) (coat b.paint)

theorem seen (s : Simple K) (u : Dim) (x y : Point) :
    (model.den s.source (named K)).observe u x y = (coat s.paint).act u := by
  induction s generalizing u x y with
  | atom a =>
    rw [paint,coat_act,coat,Tree.act_comp]
    rfl
  | arr a b ha hb =>
    rw [source, Frame.den_arr, Form.observe,paint,coat_act,coat,Tree.act_comp]
    simp only [Form.arr,Form.arrRead,Tree.act_arr,ha,hb]

theorem rigid (s : Simple K) : Rigid (model.den s.source (named K)) := by
  intro x y z w
  rw [s.seen,s.seen]

end Simple
end TLCA12.Color
