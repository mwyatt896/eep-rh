import EEPRH.HatHull.CAPFWindowFiniteTerminalPacking

namespace EEPRH.HatHull.CAPFWindowDivergentReachabilitySearch

open MetaTile
open CAPReturnFourierModule
open CAPInternalWindowIFS
open CAPWindowContactScaffold
open CAPFWindowFirstReturn
open CAPFWindowFiniteTerminalPacking

/-!
This module is a discovery aid only.  It searches the exact finite occurrence
graph using the integral four-coordinate CAP arithmetic.  Any witness found
here is subsequently restated as a kernel-checked theorem without relying on
the search.
-/

def capCoordinates4 (coefficient : CAPCoeff) :
    ℤ × ℤ × ℤ × ℤ :=
  (coefficient.re.re, coefficient.re.im,
    coefficient.im.re, coefficient.im.im)

def windowClassCode (state : CAPWindowClass) : Nat :=
  6 * (match state.1 with
    | H => 0
    | T => 1
    | P => 2
    | F => 3) + state.2.1

def edgeCode (edge : CAPWindowEdge) : Nat × Nat :=
  (windowClassCode edge.1, edge.2.1)

structure SearchNode where
  shift : CAPCoeff
  leftCurrent : CAPWindowClass
  rightCurrent : CAPWindowClass
  path : List (Nat × Nat)

def allMetaTiles : List MetaTile := [H, T, P, F]

def allWindowClasses : List CAPWindowClass :=
  allMetaTiles.flatMap fun kind =>
    (List.finRange 6).map fun orientation =>
      (kind, orientation)

def edgesFromClass (source : CAPWindowClass) : List CAPWindowEdge :=
  (List.finRange (substitutionWord source.1).length).map fun slot =>
    ⟨source, slot⟩

def allWindowEdges : List CAPWindowEdge :=
  allWindowClasses.flatMap edgesFromClass

def incomingEdges (target : CAPWindowClass) : List CAPWindowEdge :=
  allWindowEdges.filter fun edge => edgeTarget edge = target

def initialNodes : List SearchNode :=
  allWindowClasses.flatMap fun target =>
    (incomingEdges target).flatMap fun leftEdge =>
      (incomingEdges target).filterMap fun rightEdge =>
        if leftEdge = rightEdge then none else
          some
            { shift := descendShift 0 leftEdge rightEdge
              leftCurrent := edgeSource leftEdge
              rightCurrent := edgeSource rightEdge
              path := [((edgeCode leftEdge).1,
                (edgeCode leftEdge).2 * 10000 +
                  (edgeCode rightEdge).1 * 100 +
                  (edgeCode rightEdge).2)] }

def nextNodes (nodes : List SearchNode) : List SearchNode :=
  nodes.flatMap fun node =>
    (incomingEdges node.leftCurrent).flatMap fun leftEdge =>
      (incomingEdges node.rightCurrent).map fun rightEdge =>
        { shift := descendShift node.shift leftEdge rightEdge
          leftCurrent := edgeSource leftEdge
          rightCurrent := edgeSource rightEdge
          path := node.path ++
            [((edgeCode leftEdge).1,
              (edgeCode leftEdge).2 * 10000 +
                (edgeCode rightEdge).1 * 100 +
                (edgeCode rightEdge).2)] }

def isZeroF0F0 (node : SearchNode) : Bool :=
  decide (node.shift = 0 ∧
    node.leftCurrent = f0WindowClass ∧
    node.rightCurrent = f0WindowClass)

def searchAtDepth : Nat → List SearchNode
  | 0 => initialNodes
  | depth + 1 => nextNodes (searchAtDepth depth)

def firstZeroWitness (maxDepth : Nat) : Option SearchNode :=
  (List.range (maxDepth + 1)).foldl
    (fun result depth =>
      match result with
      | some node => some node
      | none => (searchAtDepth depth).find? isZeroF0F0)
    none

#eval (Fintype.elems : Finset (IncomingEdge f0WindowClass)).card
#eval (List.range 8).map fun depth =>
  (depth + 1, (searchAtDepth depth).length,
    (searchAtDepth depth).countP isZeroF0F0)
#eval (firstZeroWitness 7).map fun node =>
  (capCoordinates4 node.shift,
    windowClassCode node.leftCurrent,
    windowClassCode node.rightCurrent,
    node.path)

end EEPRH.HatHull.CAPFWindowDivergentReachabilitySearch
