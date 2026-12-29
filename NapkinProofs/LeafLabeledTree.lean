module

inductive LeafLabeledTree T where
| leaf (data : T)
| node (left right : LeafLabeledTree T)

#check LeafLabeledTree.node (LeafLabeledTree.leaf 5) (LeafLabeledTree.leaf 7)
#check LeafLabeledTree.leaf 10
